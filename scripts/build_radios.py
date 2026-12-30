#!/usr/bin/env python3
"""
TVPortugal-Lists — Generador automático diario de listas de Radio verificadas (Portugal y España).

Fuentes recolectadas:
  1. M3UPT (Portugal)
  2. TDTChannels Radio (España)
  3. Radio Browser API (Portugal y España, usando siempre la URL permanente)

Validación estricta en dos fases (100% compatible con ExoPlayer/OkHttp):
  Fase 1 (HTTP/OkHttp):
    - HTTP 200 real (descarta Shoutcast v1 "ICY 200 OK" incompatibles con OkHttp).
    - Descarta páginas HTML y archivos finitos cortos (< 2 MB o HLS VOD < 90 s).
    - Prioriza streams directos Icecast/Flumotion/MP3 sobre redirectores Triton/PHP.
    - Para emisoras en Triton Digital (`/api/livestream-redirect/*AAC.aac`, como LOS40,
      Onda Cero, RFM o Renascença), prueba automáticamente las variantes estables `.mp3`
      y `.m3u8` (HLS) antes que `.aac`, evitando bloqueos/bucles de ExoPlayer.
  Fase 2 (Decodificación real con ffprobe + ffmpeg):
    - Verifica pista de audio con códec compatible con ExoPlayer (mp3, aac, opus, vorbis, flac).
    - Decodifica 3 segundos reales de audio continuo antes de dar la emisora por válida.
"""

from __future__ import annotations

import concurrent.futures
import datetime
import json
import os
import re
import shutil
import subprocess
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

USER_AGENT = (
    "Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/128.0.0.0 Mobile Safari/537.36"
)

M3UPT_URLS = [
    "https://raw.githubusercontent.com/LITUATUI/M3UPT/main/M3U/M3UPT.m3u",
    "https://m3upt.com/iptv",
]
TDT_RADIO_URLS = [
    "https://www.tdtchannels.com/lists/radio.m3u8",
]
RADIO_BROWSER_MIRRORS = [
    "https://de1.api.radio-browser.info",
    "https://at1.api.radio-browser.info",
    "https://nl1.api.radio-browser.info",
]

MIN_STATIONS_TO_OVERWRITE = 10
MAX_WORKERS = 16
PROBE_TIMEOUT_SEC = 6.0
FFMPEG_TIMEOUT_SEC = 12.0
AUDIO_MIN_BYTES = 4096
MAX_CANDIDATES_DEFAULT = 6
MAX_CANDIDATES_PRIORITY = 12
MAX_PT_STATIONS = 120
MAX_ES_STATIONS = 100

EXOPLAYER_AUDIO_CODECS = {"mp3", "aac", "opus", "vorbis", "flac", "pcm_s16le", "mp2"}
EPHEMERAL_TOKEN_RE = re.compile(
    r"(?:[?&](?:token|hdnts|wmsauthsign|tdsdk|sbmid|expires|exp|sig|signature|auth|session|sid|key)=)",
    re.I,
)
TRITON_REDIRECT_RE = re.compile(
    r"^(https?://[^/]+/api/livestream-redirect/)([^/?#]+)$",
    re.I,
)

HAS_FFPROBE = shutil.which("ffprobe") is not None
HAS_FFMPEG = shutil.which("ffmpeg") is not None

LOGO_ATTR_RE = re.compile(r'(?:tvg-logo|logo)\s*=\s*["\']([^"\']*)["\']', re.I)
TVG_ID_RE = re.compile(r'tvg-id\s*=\s*["\']([^"\']*)["\']', re.I)
GROUP_ATTR_RE = re.compile(r'group-title\s*=\s*["\']([^"\']*)["\']', re.I)
ALT_SUFFIX_RE = re.compile(
    r'\s*[\[\(]\s*(?:alternativ[ao]|alt|backup|mirror|respaldo|opci[oó]n\s*\d+|opt\s*\d+|\d+\s*kbps|hd|hq|lq|aac|mp3|portugal|espana|españa)\s*[\]\)]\s*$',
    re.I,
)
GEO_TAG_RE = re.compile(
    r'\s*[\[\(]\s*(?:geo(?:[-\s]?blocked)?(?:\s+[a-z]{2,4})?|not\s*24/7)\s*[\]\)]',
    re.I,
)

# Emisoras/bloques excluidos en Portugal (extranjeras o bloqueadas)
EXCLUDED_PT_TOKENS = (
    "drm test", "beachcam", "fallback", "radio sbsr", "sbsr",
    "radio universitaria do minho", "radio intereconomia", "hispantv",
    "venice classic", "bbc ", "bbc radio", "france inter", "france info",
    "france culture", "france musique", "france bleu", "fip", "rfi", "nrj",
    "fun radio", "skyrock", "cherie fm", "europe 1", "europe 2", "rtl2",
    "rtl 102", "rai radio", "radio italia", "radio deejay", "radio 105",
    "virgin radio", "montecarlo", "radio swiss", "swiss jazz", "swiss classic",
    "swiss pop", "classic fm", "capital fm", "absolute radio", "talksport",
    "lbc", "npr", "kexp", "wfmu", "somafm", "soma fm", "antenne bayern",
    "deutschlandfunk", "1live", "tsf jazz",
    "alive fm",
)

# URLs o endpoints concretos excluidos por caída o bloqueo en origen (sin afectar a otras emisoras del mismo host)
EXCLUDED_URL_SUBSTRINGS = (
    "radios2.justweb.pt/8002",
)

# Emisoras excluidas en España (extranjeras o bloqueadas)
EXCLUDED_ES_TOKENS = (
    "intereconomia", "hispantv", "hispan tv", "real madrid",
    "mexico", "alemania", "latinoamerica", "colombia", "argentina",
    "peru", "chile", "ecuador", "venezuela", "uruguay", "paraguay",
    "bolivia", "gibraltar", "deutschland",
)

# Orden prioritario de emisoras principales en Portugal (se evalúa por coincidencia más larga primero)
PT_PRIORITY_RULES: List[Tuple[str, int]] = [
    ("antena 1", 1),
    ("antena 2", 2),
    ("antena 3", 3),
    ("radio comercial", 4),
    ("rfm oceano pacifico", 15),
    ("rfm oitentas", 16),
    ("rfm dancefloor", 17),
    ("rfm on the rock", 18),
    ("rfm", 5),
    ("m80", 6),
    ("cidade fm", 7),
    ("cidade", 8),
    ("mega hits", 9),
    ("renascenca", 10),
    ("tsf", 11),
    ("observador", 12),
    ("smooth fm", 13),
    ("smooth", 14),
    ("orbital", 19),
    ("oxigenio", 20),
    ("radar", 21),
    ("nova era", 22),
    ("hiper fm", 23),
    ("super fm", 24),
    ("amalia", 25),
    ("batida", 26),
    ("vodafone fm", 27),
    ("rtp africa", 28),
    ("rtp lusitania", 29),
    ("rtp fado", 30),
    ("rtp vida", 31),
    ("rtp zig zag", 32),
]

# Orden prioritario de cadenas en España: (keyword, rank, nombre_canonico)
ES_PRIORITY_RULES: List[Tuple[str, int, str]] = [
    ("radio clasica", 2, "Radio Clásica (RNE)"),
    ("radio exterior", 6, "Radio Exterior (RNE)"),
    ("radio nacional", 1, "RNE Radio Nacional"),
    ("rne radio 3", 3, "Radio 3 (RNE)"),
    ("rne radio 4", 4, "Ràdio 4 (RNE)"),
    ("rne radio 5", 5, "Radio 5 (RNE)"),
    ("radio 3", 3, "Radio 3 (RNE)"),
    ("radio 4", 4, "Ràdio 4 (RNE)"),
    ("radio 5", 5, "Radio 5 (RNE)"),
    ("rne 3", 3, "Radio 3 (RNE)"),
    ("rne 4", 4, "Ràdio 4 (RNE)"),
    ("rne 5", 5, "Radio 5 (RNE)"),
    ("rne 1", 1, "RNE Radio Nacional"),
    ("rne", 1, "RNE Radio Nacional"),
    ("cadena ser", 10, "Cadena SER"),
    ("cadena cope", 11, "COPE"),
    ("cope", 11, "COPE"),
    ("onda cero", 12, "Onda Cero"),
    ("esradio", 13, "esRadio"),
    ("radio marca", 14, "Radio Marca"),
    ("los40 classic", 21, "LOS40 Classic"),
    ("los 40 classic", 21, "LOS40 Classic"),
    ("los40 dance", 22, "LOS40 Dance"),
    ("los 40 dance", 22, "LOS40 Dance"),
    ("los40 urban", 23, "LOS40 Urban"),
    ("los 40 urban", 23, "LOS40 Urban"),
    ("los40", 20, "LOS40"),
    ("los 40", 20, "LOS40"),
    ("cadena 100", 24, "Cadena 100"),
    ("cadena dial", 25, "Cadena Dial"),
    ("europa fm", 26, "Europa FM"),
    ("rock fm", 27, "Rock FM"),
    ("rockfm", 27, "Rock FM"),
    ("kiss fm", 28, "Kiss FM"),
    ("hit fm", 29, "Hit FM"),
    ("radiole", 30, "Radiolé"),
    ("melodia fm", 31, "Melodía FM"),
    ("megastar", 32, "MegaStar FM"),
    ("loca urban", 34, "Loca Urban"),
    ("loca fm", 33, "Loca FM"),
    ("ibiza global", 35, "Ibiza Global Radio"),
    ("ibiza sonica", 36, "Ibiza Sonica"),
    ("flaixbac", 37, "Ràdio Flaixbac"),
    ("flaix fm", 38, "Flaix FM"),
    ("rac105", 41, "RAC105"),
    ("rac 105", 41, "RAC105"),
    ("rac1", 40, "RAC1"),
    ("rac 1", 40, "RAC1"),
    ("catalunya informacio", 43, "Catalunya Informació"),
    ("catalunya musica", 44, "Catalunya Música"),
    ("catalunya radio", 42, "Catalunya Ràdio"),
    ("icat", 45, "iCat"),
    ("radio galega musica", 47, "Radio Galega Música"),
    ("radio galega", 46, "Radio Galega"),
    ("onda madrid", 48, "Onda Madrid"),
    ("canal sur radio", 49, "Canal Sur Radio"),
    ("canal fiesta", 50, "Canal Fiesta Radio"),
    ("radio euskadi", 51, "Radio Euskadi"),
    ("euskadi irratia", 52, "Euskadi Irratia"),
    ("gaztea", 53, "Gaztea"),
    ("aragon radio", 54, "Aragón Radio"),
    ("a punt radio", 55, "À Punt Ràdio"),
    ("ib3 radio", 56, "IB3 Ràdio"),
    ("canarias radio", 57, "Canarias Radio"),
    ("radio maria", 58, "Radio María"),
]


@dataclass
class Candidate:
    name: str
    url: str
    logo: Optional[str]
    tvg_id: Optional[str]
    source: str
    votes: int = 0


@dataclass
class VerifiedStation:
    key: str
    name: str
    url: str
    logo: Optional[str]
    tvg_id: Optional[str]
    source: str
    latency_ms: int
    priority: int


def normalize_text(raw: str) -> str:
    decomposed = unicodedata.normalize("NFD", raw.lower().strip())
    no_accents = "".join(ch for ch in decomposed if unicodedata.category(ch) != "Mn")
    return re.sub(r"\s+", " ", no_accents).strip()


def clean_display_name(raw: str) -> str:
    s = GEO_TAG_RE.sub("", raw.strip())
    s = ALT_SUFFIX_RE.sub("", s)
    s = re.sub(r"\s{2,}", " ", s).strip(" -|•/")
    return s or raw.strip()


def matches_word_boundary(text: str, kw: str) -> bool:
    if text == kw:
        return True
    if text.startswith(kw + " ") or text.startswith(kw + "-") or text.startswith(kw + "/"):
        return True
    return re.search(rf"(?:^|[\s\-/]){re.escape(kw)}(?:$|[\s\-/])", text) is not None


def match_es_priority(name_norm: str) -> Optional[Tuple[int, str]]:
    if "ser mas" in name_norm or "ser+" in name_norm:
        return None
    for kw, rank, canonical_name in sorted(ES_PRIORITY_RULES, key=lambda r: len(r[0]), reverse=True):
        if matches_word_boundary(name_norm, kw):
            return (rank, canonical_name)
    return None


def match_pt_priority(name_norm: str) -> Optional[int]:
    stripped = re.sub(r"^radio\s+", "", name_norm).strip()
    for kw, rank in sorted(PT_PRIORITY_RULES, key=lambda r: len(r[0]), reverse=True):
        if (
            stripped == kw
            or stripped.startswith(kw + " ")
            or name_norm == kw
            or name_norm.startswith(kw + " ")
        ):
            return rank
    return None


def canonical_station_key(raw_name: str, country: str) -> Tuple[str, Optional[str]]:
    norm = normalize_text(clean_display_name(raw_name))
    if country == "ES":
        es_match = match_es_priority(norm)
        if es_match is not None:
            rank, canonical_name = es_match
            return (f"es_net_{rank}", canonical_name)
        norm = norm.replace("los 40", "los40").replace("rac 105", "rac105")
        if norm == "rac 1" or norm.startswith("rac 1 "):
            norm = "rac1" + norm[5:]
        norm = norm.replace("rock fm", "rockfm")
        norm = re.sub(r"\s+espana$", "", norm).strip()
        return (re.sub(r"[^a-z0-9 ]+", "", norm).strip(), None)

    norm = re.sub(r"^radio\s+", "", norm).strip()
    norm = re.sub(r"\s+radio$", "", norm).strip()
    norm = re.sub(r"\s+portugal$", "", norm).strip()
    norm = re.sub(r"\s+\d{2,3}[.,]\d\s*fm$", "", norm).strip()
    if norm in ("tsf", "tsf noticias", "tsf radio noticias"):
        return ("tsf", "TSF Rádio Notícias")
    if norm in ("batida", "batida fm", "batida.fm"):
        return ("batida fm", "Batida FM")
    if norm in ("orbital", "orbital fm"):
        return ("orbital", "Rádio Orbital")
    return (re.sub(r"[^a-z0-9 ]+", "", norm).strip(), None)


def resolve_streamtheworld_url(url: str) -> str:
    try:
        u = urllib.parse.urlparse(url)
        host = (u.hostname or "").lower()
        if not host.endswith(".live.streamtheworld.com"):
            return url
        mount = u.path.strip("/").split("/")[0]
        if not mount:
            return url
        if mount.upper().endswith("_SC"):
            mount = mount[:-3]
        lm = mount.lower()
        if lm.endswith((".aac", ".mp3", ".m3u8")):
            final_mount = mount
        elif lm.endswith("mp3"):
            final_mount = f"{mount}.mp3"
        else:
            final_mount = f"{mount}.aac"
        return f"https://playerservices.streamtheworld.com/api/livestream-redirect/{final_mount}"
    except Exception:
        return url


def is_triton_redirect(url: str) -> bool:
    u = url.lower()
    return (
        "streamtheworld.com" in u
        or "tritondigital" in u
        or "/api/livestream-redirect/" in u
    )


def expand_triton_variants(cand: Candidate) -> List[Candidate]:
    """
    ExoPlayer suele atascarse o entrar en bucle con los mounts `.aac` de Triton Digital
    (`/api/livestream-redirect/*AAC.aac` como LOS40, Onda Cero, RFM o Renascença).
    Genera variantes estables `.mp3` y `.m3u8` (HLS) para probarlas antes que `.aac`.
    """
    m = TRITON_REDIRECT_RE.match(cand.url)
    if not m:
        return [cand]
    prefix, mount = m.group(1), m.group(2)
    low = mount.lower()
    if low.endswith(".mp3") or low.endswith(".m3u8"):
        return [cand]

    variants: List[Candidate] = []
    # Si termina en AAC.aac o _SC, derivar el nombre base del mount (ej. LOS40AAC.aac -> LOS40)
    base = re.sub(r"\.(?:aac|mp3|m3u8)$", "", mount, flags=re.I)
    base_no_sc = re.sub(r"_SC$", "", base, flags=re.I)
    base_mp3 = re.sub(r"AAC$", "", base_no_sc, flags=re.I)

    # 1. Variante MP3 (la más estable en ExoPlayer)
    if base_mp3:
        variants.append(Candidate(cand.name, f"{prefix}{base_mp3}.mp3", cand.logo, cand.tvg_id, cand.source, cand.votes))
    # 2. Variante HLS .m3u8 (absorbe cortes y pre-rolls mucho mejor que raw AAC)
    if base_no_sc:
        variants.append(Candidate(cand.name, f"{prefix}{base_no_sc}.m3u8", cand.logo, cand.tvg_id, cand.source, cand.votes))
    # 3. Original como último recurso
    variants.append(cand)
    return variants


def has_ephemeral_token(url: str) -> bool:
    return bool(EPHEMERAL_TOKEN_RE.search(url))


def is_php_redirector(url: str) -> bool:
    path = urllib.parse.urlparse(url).path.lower()
    return path.endswith(".php") or "geoblock/" in path


def is_spanish_radio_name(name_norm: str) -> bool:
    if any(tok in name_norm for tok in ("portugal", "algarve", "lisboa", "porto")):
        return False
    return match_es_priority(name_norm) is not None or any(
        tok in name_norm for tok in ("kiss fm espana", "kiss fm es", "radio maria espana", "intereconomia", "radio 4g")
    )


def is_excluded_url(url: str) -> bool:
    u_low = url.lower()
    return any(sub in u_low for sub in EXCLUDED_URL_SUBSTRINGS)


def is_excluded(name_norm: str, country: str) -> bool:
    if country == "PT":
        if is_spanish_radio_name(name_norm):
            return True
        if any(tok in name_norm for tok in ("portugal", "lisboa", "porto", "algarve", "acores", "madeira", "fado")):
            return any(tok in name_norm for tok in ("drm test", "beachcam", "fallback", "radio sbsr", "universitaria do minho"))
        return any(tok in name_norm for tok in EXCLUDED_PT_TOKENS)
    return any(tok in name_norm for tok in EXCLUDED_ES_TOKENS)


def station_priority(name_norm: str, country: str) -> int:
    if country == "ES":
        m = match_es_priority(name_norm)
        return m[0] if m is not None else 999
    p = match_pt_priority(name_norm)
    return p if p is not None else 999


def url_preference_score(cand: Candidate, canonical_name: Optional[str] = None) -> Tuple[int, int, int, int, int, int]:
    """
    Menor puntuación = se prueba antes.
    Orden de preferencia para máxima estabilidad en ExoPlayer:
      1. Streams directos Icecast / Flumotion / MP3 (sin Triton ni PHP redirector)
      2. Triton MP3 -> Triton HLS (.m3u8) -> Triton AAC (último recurso)
      3. Emisión nacional antes que delegaciones locales
    """
    u = cand.url.lower()
    is_tokenized = 1 if has_ephemeral_token(cand.url) else 0
    is_php = 1 if is_php_redirector(cand.url) else 0
    if is_triton_redirect(cand.url):
        if u.endswith(".mp3"):
            triton_tier = 1
        elif u.endswith(".m3u8"):
            triton_tier = 2
        else:
            triton_tier = 4  # Raw Triton .aac / _SC: último recurso
    else:
        triton_tier = 0
    is_hls = 1 if (".m3u8" in u or "mpegurl" in u) else 0
    exact_national = 0
    if canonical_name:
        cn = normalize_text(canonical_name)
        nn = normalize_text(cand.name)
        exact_national = 0 if (nn == cn or "nacional" in nn or "madrid" in nn) else 1
    source_rank = {"m3upt": 0, "tdtchannels": 0, "radiobrowser": 1}.get(cand.source, 2)
    return (is_tokenized, is_php, triton_tier, is_hls, exact_national, source_rank - min(cand.votes, 1000) // 100)


def fetch_text(url: str, timeout: float = 15.0) -> Optional[str]:
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "*/*"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if resp.status != 200:
                return None
            return resp.read().decode("utf-8", errors="ignore")
    except Exception:
        return None


def parse_m3u_radios(raw: str, source: str, assume_all_radio: bool) -> List[Candidate]:
    out: List[Candidate] = []
    name, logo, tvg_id, is_radio = "", None, None, assume_all_radio
    for raw_line in raw.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.upper().startswith("#EXTINF:"):
            name = line.rsplit(",", 1)[-1].strip()
            m_logo = LOGO_ATTR_RE.search(line)
            logo = m_logo.group(1).strip() if m_logo and m_logo.group(1).strip() else None
            m_id = TVG_ID_RE.search(line)
            tvg_id = m_id.group(1).strip() if m_id and m_id.group(1).strip() else None
            m_grp = GROUP_ATTR_RE.search(line)
            grp = m_grp.group(1) if m_grp else ""
            g_norm = normalize_text(grp)
            is_radio = assume_all_radio or ("radio" in g_norm) or ("\U0001f4fb" in grp)
        elif not line.startswith("#"):
            stream_url = line.split("|", 1)[0].strip()
            if is_radio and stream_url.lower().startswith(("http://", "https://")) and name:
                out.append(
                    Candidate(
                        name=clean_display_name(name),
                        url=resolve_streamtheworld_url(stream_url),
                        logo=logo,
                        tvg_id=tvg_id,
                        source=source,
                    )
                )
            name, logo, tvg_id, is_radio = "", None, None, assume_all_radio
    return out


def fetch_radio_browser(country_code: str, limit: int = 300) -> List[Candidate]:
    for mirror in RADIO_BROWSER_MIRRORS:
        api_url = (
            f"{mirror}/json/stations/bycountrycodeexact/{country_code}"
            f"?hidebroken=true&order=votes&reverse=true&limit={limit}"
        )
        raw = fetch_text(api_url, timeout=15.0)
        if not raw:
            continue
        try:
            items = json.loads(raw)
        except Exception:
            continue
        cands: List[Candidate] = []
        for it in items:
            if not isinstance(it, dict):
                continue
            if it.get("lastcheckok") != 1:
                continue
            name = clean_display_name(str(it.get("name") or ""))
            orig_url = str(it.get("url") or "").strip()
            resolved_url = str(it.get("url_resolved") or "").strip()
            url = orig_url if orig_url.lower().startswith(("http://", "https://")) else resolved_url
            if not name or not url.lower().startswith(("http://", "https://")):
                continue
            logo = str(it.get("favicon") or "").strip() or None
            votes = int(it.get("votes") or 0)
            cands.append(
                Candidate(
                    name=name,
                    url=resolve_streamtheworld_url(url),
                    logo=logo,
                    tvg_id=None,
                    source="radiobrowser",
                    votes=votes,
                )
            )
        if cands:
            print(f"[RadioBrowser {country_code}] {len(cands)} candidatas desde {mirror}")
            return cands
    return []


def unwrap_playlist(body: str) -> Optional[str]:
    for raw_line in body.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.lower().startswith("file") and "=" in line:
            k, v = line.split("=", 1)
            if len(k.strip()) >= 5 and k.strip()[4:].isdigit():
                target = v.strip()
                if target.lower().startswith(("http://", "https://")):
                    return target
        if not line.startswith("#") and line.lower().startswith(("http://", "https://")):
            return line
    return None


def is_short_hls_vod(manifest_text: str) -> bool:
    upper = manifest_text.upper()
    if "#EXT-X-ENDLIST" not in upper:
        return False
    durations = [float(x) for x in re.findall(r"#EXTINF:\s*([0-9]+(?:\.[0-9]+)?)", manifest_text)]
    return bool(durations) and sum(durations) < 90.0


def verify_audio_with_ffmpeg(url: str) -> bool:
    if not HAS_FFPROBE or not HAS_FFMPEG:
        return True

    probe_cmd = [
        "ffprobe",
        "-v", "error",
        "-user_agent", USER_AGENT,
        "-rw_timeout", "6000000",
        "-select_streams", "a:0",
        "-show_entries", "stream=codec_name",
        "-of", "default=noprint_wrappers=1:nokey=1",
        url,
    ]
    try:
        p = subprocess.run(
            probe_cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=FFMPEG_TIMEOUT_SEC,
            text=True,
        )
        if p.returncode != 0:
            return False
        codecs = {line.strip().lower() for line in p.stdout.splitlines() if line.strip()}
        if not (codecs & EXOPLAYER_AUDIO_CODECS):
            return False
    except Exception:
        return False

    decode_cmd = [
        "ffmpeg",
        "-v", "error",
        "-user_agent", USER_AGENT,
        "-rw_timeout", "6000000",
        "-i", url,
        "-t", "3",
        "-vn",
        "-f", "null",
        "-",
    ]
    try:
        d = subprocess.run(
            decode_cmd,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            timeout=FFMPEG_TIMEOUT_SEC + 5.0,
        )
        return d.returncode == 0
    except Exception:
        return False


def probe_stream(url: str, depth: int = 0) -> Optional[Tuple[str, int]]:
    if depth > 2:
        return None
    if has_ephemeral_token(url) or is_excluded_url(url):
        return None

    stable_url = resolve_streamtheworld_url(url)
    start = time.monotonic()
    req = urllib.request.Request(
        stable_url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "*/*",
            "Connection": "close",
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=PROBE_TIMEOUT_SEC) as resp:
            if resp.status != 200:
                return None
            redirected_url = resp.geturl()
            ct = (resp.headers.get("Content-Type") or "").lower()
            cl_raw = resp.headers.get("Content-Length")

            if "text/html" in ct:
                return None

            if cl_raw and cl_raw.isdigit() and int(cl_raw) < 2_000_000 and "mpegurl" not in ct and "scpls" not in ct:
                path_clean = redirected_url.split("?", 1)[0].lower()
                if not path_clean.endswith((".pls", ".m3u", ".m3u8")):
                    return None

            chunk = resp.read(AUDIO_MIN_BYTES)
            if not chunk:
                return None
            latency_ms = int((time.monotonic() - start) * 1000)

            head_text = chunk[:1024].decode("utf-8", errors="ignore")
            head_low = head_text.lstrip().lower()
            if head_low.startswith(("<!doctype html", "<html", "<?xml")):
                return None

            path_clean = redirected_url.split("?", 1)[0].lower().rstrip("/")
            is_hls = (
                "mpegurl" in ct
                or path_clean.endswith(".m3u8")
                or "#ext-x-targetduration" in head_low
                or "#ext-x-stream-inf" in head_low
                or "#ext-x-version" in head_low
            )
            if is_hls:
                if "#extm3u" not in head_low:
                    return None
                if is_short_hls_vod(head_text):
                    return None
                if not verify_audio_with_ffmpeg(stable_url):
                    return None
                return (stable_url, latency_ms)

            is_pl = (
                "scpls" in ct
                or path_clean.endswith((".pls", ".m3u"))
                or head_low.startswith("[playlist]")
            )
            if is_pl:
                inner = unwrap_playlist(head_text)
                if inner and inner != stable_url:
                    return probe_stream(inner, depth + 1)
                return None

            if len(chunk) < AUDIO_MIN_BYTES:
                return None
            if not verify_audio_with_ffmpeg(stable_url):
                return None
            return (stable_url, latency_ms)
    except Exception:
        return None


def sanitize_logo(station_name: str, logo_url: Optional[str]) -> Optional[str]:
    if not logo_url:
        return None
    u = logo_url.strip()
    if u.startswith("//"):
        u = "https:" + u
    if not u.lower().startswith(("http://", "https://")):
        return None
    norm_name = normalize_text(station_name)
    u_low = u.lower()
    if "marcoense" not in norm_name and "marcoense" in u_low:
        return None
    return u.replace(" ", "%20")


def verify_logo(station_name: str, logo_url: Optional[str]) -> Optional[str]:
    clean = sanitize_logo(station_name, logo_url)
    if not clean:
        return None
    req = urllib.request.Request(clean, headers={"User-Agent": USER_AGENT}, method="HEAD")
    try:
        with urllib.request.urlopen(req, timeout=3.0) as resp:
            if resp.status == 200:
                ct = (resp.headers.get("Content-Type") or "").lower()
                if "image" in ct or clean.lower().endswith((".png", ".jpg", ".jpeg", ".webp", ".svg", ".ico")):
                    return clean
    except Exception:
        pass
    return None


def verify_station_group(
    key: str,
    candidates: List[Candidate],
    canonical_name: Optional[str],
    country: str,
) -> Optional[VerifiedStation]:
    max_cands = MAX_CANDIDATES_PRIORITY if canonical_name else MAX_CANDIDATES_DEFAULT

    expanded: List[Candidate] = []
    for c in candidates:
        expanded.extend(expand_triton_variants(c))

    ordered = sorted(expanded, key=lambda c: url_preference_score(c, canonical_name))
    seen_urls = set()
    deduped: List[Candidate] = []
    for c in ordered:
        if c.url not in seen_urls:
            seen_urls.add(c.url)
            deduped.append(c)
        if len(deduped) >= max_cands:
            break

    display_name = canonical_name or next((c.name for c in deduped if c.source != "radiobrowser"), deduped[0].name)
    tvg_id = next((c.tvg_id for c in deduped if c.tvg_id), None)

    for cand in deduped:
        probed = probe_stream(cand.url)
        if probed is not None:
            stable_url, latency_ms = probed
            logo = None
            for lc in deduped:
                if lc.logo:
                    logo = verify_logo(display_name, lc.logo)
                    if logo:
                        break
            prio = station_priority(normalize_text(display_name), country)
            return VerifiedStation(
                key=key,
                name=display_name,
                url=stable_url,
                logo=logo,
                tvg_id=tvg_id,
                source=cand.source,
                latency_ms=latency_ms,
                priority=prio,
            )
    return None


def build_country_list(
    country: str,
    raw_candidates: List[Candidate],
    max_stations: int,
) -> Tuple[List[VerifiedStation], int]:
    grouped: Dict[str, List[Candidate]] = {}
    canonical_names: Dict[str, Optional[str]] = {}
    for c in raw_candidates:
        n_norm = normalize_text(c.name)
        if not n_norm or is_excluded(n_norm, country) or is_excluded_url(c.url):
            continue
        key, canonical_name = canonical_station_key(c.name, country)
        if len(key) < 2:
            continue
        grouped.setdefault(key, []).append(c)
        if canonical_name and key not in canonical_names:
            canonical_names[key] = canonical_name

    def group_rank(item: Tuple[str, List[Candidate]]) -> Tuple[int, int, int, str]:
        k, cands = item
        cname = canonical_names.get(k)
        prio = station_priority(normalize_text(cname or cands[0].name), country)
        has_curated = 0 if any(c.source != "radiobrowser" for c in cands) else 1
        max_votes = max((c.votes for c in cands), default=0)
        return (prio, has_curated, -max_votes, k)

    ordered_groups = sorted(grouped.items(), key=group_rank)[: max_stations * 2]
    total_tested = len(ordered_groups)

    verified: List[VerifiedStation] = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
        futures = [
            pool.submit(verify_station_group, key, cands, canonical_names.get(key), country)
            for key, cands in ordered_groups
        ]
        for fut in concurrent.futures.as_completed(futures):
            try:
                res = fut.result()
                if res is not None:
                    verified.append(res)
            except Exception:
                pass

    final_by_url: Dict[str, VerifiedStation] = {}
    for st in sorted(verified, key=lambda s: (s.priority, s.latency_ms, normalize_text(s.name))):
        if st.url not in final_by_url:
            final_by_url[st.url] = st

    final_list = sorted(
        final_by_url.values(),
        key=lambda s: (s.priority, normalize_text(s.name)),
    )[:max_stations]
    return final_list, total_tested


def write_m3u(path: str, stations: List[VerifiedStation], group_title: str) -> None:
    lines = ["#EXTM3U"]
    for st in stations:
        attrs = []
        if st.tvg_id:
            attrs.append(f'tvg-id="{st.tvg_id}"')
        if st.logo:
            attrs.append(f'tvg-logo="{st.logo}"')
        attrs.append(f'group-title="{group_title}"')
        safe_name = st.name.replace(",", " ")
        lines.append(f'#EXTINF:-1 {" ".join(attrs)},{safe_name}')
        lines.append(st.url)
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")


def main() -> None:
    print(f"Validación ffmpeg/ffprobe activa: ffprobe={HAS_FFPROBE}, ffmpeg={HAS_FFMPEG}")
    pt_candidates: List[Candidate] = []
    es_candidates: List[Candidate] = []

    # 1. M3UPT
    for url in M3UPT_URLS:
        raw = fetch_text(url)
        if raw and "#EXTINF" in raw:
            m3upt_radios = parse_m3u_radios(raw, source="m3upt", assume_all_radio=False)
            for c in m3upt_radios:
                if is_spanish_radio_name(normalize_text(c.name)):
                    es_candidates.append(c)
                else:
                    pt_candidates.append(c)
            print(f"[M3UPT] {len(m3upt_radios)} radios extraídas desde {url}")
            break

    # 2. TDTChannels Radio (ES)
    for url in TDT_RADIO_URLS:
        raw = fetch_text(url)
        if raw and "#EXTINF" in raw:
            tdt_radios = parse_m3u_radios(raw, source="tdtchannels", assume_all_radio=True)
            es_candidates.extend(tdt_radios)
            print(f"[TDTChannels] {len(tdt_radios)} radios extraídas desde {url}")
            break

    # 3. Radio Browser (PT y ES)
    pt_candidates.extend(fetch_radio_browser("PT", limit=300))
    es_candidates.extend(fetch_radio_browser("ES", limit=300))

    pt_verified, pt_tested = build_country_list("PT", pt_candidates, MAX_PT_STATIONS)
    es_verified, es_tested = build_country_list("ES", es_candidates, MAX_ES_STATIONS)

    print(f"Portugal: {len(pt_verified)} emisoras verificadas (de {pt_tested} probadas)")
    print(f"España:   {len(es_verified)} emisoras verificadas (de {es_tested} probadas)")

    if len(pt_verified) >= MIN_STATIONS_TO_OVERWRITE:
        write_m3u("radios-pt.m3u", pt_verified, group_title="Rádios")
    else:
        print("AVISO: Muy pocas radios PT verificadas; se mantiene el archivo radios-pt.m3u previo.")

    if len(es_verified) >= MIN_STATIONS_TO_OVERWRITE:
        write_m3u("radios-es.m3u", es_verified, group_title="Rádios")
    else:
        print("AVISO: Muy pocas radios ES verificadas; se mantiene el archivo radios-es.m3u previo.")

    status = {
        "updated_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "ffmpeg_verified": HAS_FFPROBE and HAS_FFMPEG,
        "portugal": {"verified": len(pt_verified), "tested": pt_tested},
        "spain": {"verified": len(es_verified), "tested": es_tested},
    }
    with open("status.json", "w", encoding="utf-8", newline="\n") as f:
        json.dump(status, f, ensure_ascii=False, indent=2)
        f.write("\n")

    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary_path:
        with open(summary_path, "a", encoding="utf-8") as sf:
            sf.write("## Actualización automática de Radios — TVPortugal-Lists\n\n")
            sf.write(f"- **Fecha (UTC):** `{status['updated_utc']}`\n")
            sf.write(f"- **Verificación real de audio (ffmpeg):** `{'Sí' if status['ffmpeg_verified'] else 'No'}`\n")
            sf.write(f"- **Portugal (`radios-pt.m3u`):** {len(pt_verified)} operativas (de {pt_tested} comprobadas)\n")
            sf.write(f"- **España (`radios-es.m3u`):** {len(es_verified)} operativas (de {es_tested} comprobadas)\n")


if __name__ == "__main__":
    main()
