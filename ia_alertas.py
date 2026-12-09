"""
Alertas de noticias de Inteligencia Artificial.

Vigila blogs oficiales, medios y Google Noticias (lista en fuentes_ia.txt) y
manda por Telegram un RESUMEN con las noticias nuevas sobre IA, agrupadas por
categoría. Está pensado para ejecutarse 4 veces al día (una pasada cada ~6 h).

Va a SU PROPIA conversación de Telegram, separada del bot de videojuegos:
solo usa las variables IA_*, nunca TELEGRAM_CHAT_ID.

Variables de entorno:
  IA_BOT_TOKEN    token del bot de IA (obligatoria)
  IA_CHAT_ID      chat/grupo/canal destino (obligatoria)
  IA_THREAD_ID    (opcional) id del tema (topic) si el grupo usa temas

Prueba local sin enviar nada:
  python ia_alertas.py --dry-run
"""

import os
import re
import sys
import json
import html
import time
import difflib
import argparse
import unicodedata
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode

import feedparser
import requests, reintentos

# --------------------------------------------------------------------------
# CONFIGURACIÓN
# --------------------------------------------------------------------------

VENTANA_HORAS = 7                 # ventana de la PRIMERA pasada (después se cuenta desde la última pasada)
MAX_VENTANA_HORAS = 30            # tope si el bot estuvo parado mucho tiempo
MAX_NOTICIAS_POR_PASADA = 40      # tope de noticias en cada resumen (las más importantes primero)
MAX_CARACTERES_MENSAJE = 3800     # Telegram admite 4096; el resumen se parte en varios mensajes si hace falta
UMBRAL_TITULO_PARECIDO = 0.75     # mismo titular en dos medios -> se avisa una vez
UMBRAL_PALABRAS_COMUNES = 0.60    # idem, comparando palabras clave
HORAS_MEMORIA_TITULOS = 48
FALLOS_PARA_AVISAR = 2            # pasadas seguidas fallando antes de avisar de una fuente
RESUMEN_MAX = 220
HILOS = 8
TIMEOUT_RED = 20
ARCHIVO_ESTADO = "estado_ia.json"
ARCHIVO_FUENTES = "fuentes_ia.txt"

USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"
)

# "AI" e "IA" solo cuentan en mayúsculas (si no, "ai" o "ia" aparecen dentro de otras cosas).
PATRON_IA_MAYUS = re.compile(r"\b(AI|IA|AGI|LLMs?|GPT-?\d*\w*)\b")
PATRON_IA = re.compile(
    r"artificial intelligence|inteligencia artificial|machine learning|aprendizaje autom|"
    r"deep ?learning|neural|chatbot|generative|generativ|agentic|agentes? de ia|"
    r"openai|anthropic|claude|chatgpt|gemini|deepmind|llama|mistral|grok|\bxai\b|"
    r"copilot|deepseek|qwen|perplexity|midjourney|stable diffusion|\bsora\b|veo \d|"
    r"hugging ?face|transformer model|foundation model|language model|modelo de lenguaje|"
    r"nvidia (blackwell|rubin|h\d00|b\d00)|robot(s|ics)? (humanoid|humanoide)|humanoid",
    re.IGNORECASE,
)

PATRON_EXCLUIR = re.compile(
    r"\bdeals?\b|discount|coupon|black friday|cyber monday|gift guide|giveaway|"
    r"best .{0,40}(to buy|of 20\d\d)|where to buy|oferta|cupón|chollo|sorteo|"
    r"horoscop|crossword|wordle|\bquiz\b",
    re.IGNORECASE,
)

# Clasificación (el orden manda: la primera que encaje).
CLASES = [
    ("🚀 Lanzamiento", re.compile(
        r"launch|releas|introduc|unveil|rolls? out|rolling out|now available|debut|"
        r"announc|new model|open[- ]sourc|"
        r"lanza|presenta|nuevo modelo|disponible|estrena|"
        r"\bGPT-?\d|claude \d|gemini \d|llama \d|grok \d|qwen ?\d|deepseek[- ]?[vr]?\d",
        re.IGNORECASE)),
    ("💰 Negocio", re.compile(
        r"raises?|funding|valuation|acquir|acquisition|\bIPO\b|invests?|investment|"
        r"billion|partnership|layoffs?|"
        r"ronda de|adquiere|compra|inversi|mil millones|alianza|despidos",
        re.IGNORECASE)),
    ("⚖️ Regulación", re.compile(
        r"regulat|lawsuit|sues?\b|court|\bban(s|ned)?\b|AI Act|copyright|antitrust|"
        r"senate|congress|"
        r"ley\b|demanda|regulaci|tribunal|prohíbe|derechos de autor",
        re.IGNORECASE)),
    ("🔬 Investigación", re.compile(
        r"paper|research|study|benchmark|breakthrough|arxiv|scientists|"
        r"investigaci|estudio|descubrimiento|científicos",
        re.IGNORECASE)),
]
ETIQUETA_DEFECTO = "📰 Noticia"

IA_BOT_TOKEN = os.environ.get("IA_BOT_TOKEN")
IA_CHAT_ID = os.environ.get("IA_CHAT_ID")
IA_THREAD_ID = os.environ.get("IA_THREAD_ID") or None

MODOS = {"oficial", "todo", "filtrar", "relevante"}


# --------------------------------------------------------------------------
# ESTADO
# --------------------------------------------------------------------------


def estado_vacio():
    return {"iniciado": False, "ultima_pasada": None, "alertados": [], "titulos": [], "fallos": {}, "fallos_avisados": []}


def cargar_estado():
    if os.path.exists(ARCHIVO_ESTADO):
        try:
            with open(ARCHIVO_ESTADO, "r", encoding="utf-8") as f:
                datos = json.load(f)
            base = estado_vacio()
            base.update(datos)
            return base
        except Exception as e:
            print(f"[aviso] estado ilegible, se empieza de cero: {e}", file=sys.stderr)
    return estado_vacio()


def guardar_estado(estado):
    estado["alertados"] = estado["alertados"][-3000:]
    estado["titulos"] = estado["titulos"][-400:]
    with open(ARCHIVO_ESTADO, "w", encoding="utf-8") as f:
        json.dump(estado, f, ensure_ascii=False, indent=2, sort_keys=True)


# --------------------------------------------------------------------------
# LISTA DE FUENTES
# --------------------------------------------------------------------------


def leer_fuentes(ruta=ARCHIVO_FUENTES):
    """Devuelve lista de dicts {nombre, url, modo}."""
    fuentes = []
    vistas = set()
    with open(ruta, "r", encoding="utf-8") as f:
        for n, linea in enumerate(f, 1):
            linea = linea.strip()
            if not linea or linea.startswith("#"):
                continue
            # el '#' solo es comentario si va precedido de espacio (las URLs pueden llevar #)
            linea = re.split(r"\s#", linea, maxsplit=1)[0].strip()
            partes = [p.strip() for p in linea.split("|")]
            if len(partes) < 2 or not partes[1].startswith("http"):
                print(f"[aviso] línea {n} de {ruta} no válida: {linea}", file=sys.stderr)
                continue
            nombre, url = partes[0], partes[1]
            modo = partes[2].lower() if len(partes) > 2 and partes[2] else "filtrar"
            if modo not in MODOS:
                print(f"[aviso] línea {n}: modo '{modo}' desconocido, uso 'filtrar'", file=sys.stderr)
                modo = "filtrar"
            if url.lower() in vistas:
                continue
            vistas.add(url.lower())
            fuentes.append({"nombre": nombre, "url": url, "modo": modo})
    return fuentes


# --------------------------------------------------------------------------
# LECTURA DE FEEDS
# --------------------------------------------------------------------------

PARAMS_SEGUIMIENTO = re.compile(r"^(utm_|fbclid|gclid|mc_|ref$|ref_|source$|cmpid)", re.IGNORECASE)


def normalizar_url(url):
    try:
        p = urlsplit(url.strip())
        query = [(k, v) for k, v in parse_qsl(p.query, keep_blank_values=True) if not PARAMS_SEGUIMIENTO.match(k)]
        ruta = p.path.rstrip("/") or "/"
        return urlunsplit((p.scheme.lower(), p.netloc.lower(), ruta, urlencode(query), ""))
    except Exception:
        return url.strip()


def limpiar_html(texto):
    texto = re.sub(r"<[^>]+>", " ", texto or "")
    texto = html.unescape(texto)
    return re.sub(r"\s+", " ", texto).strip()


def recortar(texto, n):
    if len(texto) <= n:
        return texto
    return texto[: n - 1].rsplit(" ", 1)[0].rstrip(".,;:") + "…"


def fecha_entrada(entrada):
    for campo in ("published_parsed", "updated_parsed"):
        valor = entrada.get(campo)
        if valor:
            return datetime(*valor[:6], tzinfo=timezone.utc)
    return None


def quitar_medio_del_titulo(titulo):
    """Google Noticias añade ' - Nombre del medio' al final del titular."""
    return re.sub(r"\s[-–—|]\s[^-–—|]{2,40}$", "", titulo).strip()


def noticias_de_feed(contenido, fuente):
    feed = feedparser.parse(contenido)
    noticias = []
    es_google = "news.google.com" in fuente["url"]
    for e in feed.entries:
        enlace = (e.get("link") or "").strip()
        titulo = limpiar_html(e.get("title") or "")
        if not enlace or not titulo:
            continue
        publicado = fecha_entrada(e)
        if not publicado:
            continue
        medio = fuente["nombre"]
        if es_google:
            origen = e.get("source")
            nombre_medio = (origen.get("title") if isinstance(origen, dict) else "") or ""
            if nombre_medio:
                medio = nombre_medio
            titulo = quitar_medio_del_titulo(titulo)
            resumen = ""   # el resumen de Google Noticias es solo una lista de enlaces
        else:
            resumen = recortar(limpiar_html(e.get("summary") or e.get("description") or ""), RESUMEN_MAX)
        if resumen and normalizar(resumen) == normalizar(titulo):
            resumen = ""
        noticias.append(
            {
                "id": normalizar_url(enlace),
                "titulo": titulo,
                "resumen": resumen,
                "fuente": medio,
                "modo": fuente["modo"],
                "publicado": publicado,
                "url": enlace,
            }
        )
    return noticias


def descargar_feed(fuente):
    """Devuelve (contenido|None). Lanza nada: los fallos se cuentan fuera."""
    try:
        resp = requests.get(
            fuente["url"],
            headers={"User-Agent": USER_AGENT, "Accept": "application/rss+xml, application/atom+xml, application/xml, text/xml, */*"},
            timeout=TIMEOUT_RED,
        )
        if resp.status_code != 200:
            print(f"  [aviso] {fuente['nombre']} respondió {resp.status_code}", file=sys.stderr)
            return None
        return resp.content
    except Exception as e:
        print(f"  [aviso] no se pudo leer {fuente['nombre']}: {e}", file=sys.stderr)
        return None


# --------------------------------------------------------------------------
# FILTROS
# --------------------------------------------------------------------------


def habla_de_ia(texto):
    return bool(PATRON_IA_MAYUS.search(texto) or PATRON_IA.search(texto))


def clasificar(titulo, resumen=""):
    texto = f"{titulo} {resumen}"
    for etiqueta, patron in CLASES:
        if patron.search(texto):
            return etiqueta
    return ETIQUETA_DEFECTO


def pasa_filtro(n):
    texto = f"{n['titulo']} {n['resumen']}"
    if PATRON_EXCLUIR.search(n["titulo"]):
        return False
    modo = n["modo"]
    if modo in ("oficial", "todo"):
        return True
    if not habla_de_ia(texto):
        return False
    if modo == "relevante":
        return clasificar(n["titulo"], n["resumen"]) != ETIQUETA_DEFECTO
    return True  # filtrar


def normalizar(t):
    t = unicodedata.normalize("NFKD", t.lower()).encode("ascii", "ignore").decode("ascii")
    return re.sub(r"\s+", " ", re.sub(r"[^a-z0-9\s]", " ", t)).strip()


PALABRAS_VACIAS = set(
    "the a an of to in on for and or is are with by at from as this that its it how why what new "
    "el la los las un una de del en y o para con por que se su sus al lo como mas nuevo nueva".split()
)


def palabras_clave(norm):
    return {w for w in norm.split() if len(w) > 2 and w not in PALABRAS_VACIAS}


PATRON_PRODUCTO = re.compile(
    r"\b(gpt|claude|gemini|llama|grok|qwen|deepseek|sora|veo|mistral|kimi|glm)\s?v?(\d+)\b"
)
HORAS_MISMO_PRODUCTO = 12


def productos(norm):
    """Modelos citados en un título normalizado: 'gpt 6' -> {'gpt6'}."""
    return {f"{m.group(1)}{m.group(2)}" for m in PATRON_PRODUCTO.finditer(norm)}


def registro_titulo(norm, ahora):
    return {"n": norm, "k": sorted(palabras_clave(norm)), "p": sorted(productos(norm)), "fecha": ahora.isoformat()}


def es_repetido(noticia, titulos_previos, ahora):
    """True si ya se avisó de la misma historia: título casi igual, mismas palabras
    clave, o el mismo modelo (GPT-6, Claude 5...) citado hace menos de 12 horas."""
    n = normalizar(noticia["titulo"])
    claves = palabras_clave(n)
    prods = productos(n)
    for previo in titulos_previos:
        if prods and prods & set(previo.get("p", [])):
            if datetime.fromisoformat(previo["fecha"]) >= ahora - timedelta(hours=HORAS_MISMO_PRODUCTO):
                return True
        pn = previo.get("n", "")
        if difflib.SequenceMatcher(None, n, pn).ratio() >= UMBRAL_TITULO_PARECIDO:
            return True
        pc = set(previo.get("k", []))
        if len(claves) >= 4 and len(pc) >= 4:
            comunes = len(claves & pc) / min(len(claves), len(pc))
            if comunes >= UMBRAL_PALABRAS_COMUNES:
                return True
    return False


# --------------------------------------------------------------------------
# TELEGRAM
# --------------------------------------------------------------------------


def base_telegram(metodo):
    return f"https://api.telegram.org/bot{IA_BOT_TOKEN}/{metodo}"


def enviar_texto(texto, preview=True):
    datos = {
        "chat_id": IA_CHAT_ID,
        "parse_mode": "HTML",
        "text": texto[:4000],
        "disable_web_page_preview": not preview,
    }
    if IA_THREAD_ID:
        datos["message_thread_id"] = IA_THREAD_ID
    for intento in range(2):
        try:
            resp = requests.post(base_telegram("sendMessage"), data=datos, timeout=30)
        except Exception as e:
            print(f"[error] Telegram: {e}", file=sys.stderr)
            return False
        if resp.status_code == 200:
            return True
        if resp.status_code == 429 and intento == 0:
            try:
                espera = int(resp.json().get("parameters", {}).get("retry_after", 5))
            except Exception:
                espera = 5
            time.sleep(min(espera, 30))
            continue
        print(f"[error] Telegram {resp.status_code}: {resp.text}", file=sys.stderr)
        return False
    return False


def texto_alerta(n):
    etiqueta = clasificar(n["titulo"], n["resumen"])
    oficial = " 🏛️" if n["modo"] == "oficial" else ""
    partes = [
        f"{etiqueta}{oficial} · <b>{html.escape(n['fuente'])}</b>",
        html.escape(n["titulo"]),
    ]
    if n["resumen"]:
        partes.append(f"<i>{html.escape(n['resumen'])}</i>")
    partes.append(f'🔗 <a href="{html.escape(n["url"], quote=True)}">Leer noticia</a>')
    return "\n\n".join([partes[0] + "\n" + partes[1]] + partes[2:])


# --------------------------------------------------------------------------
# RESUMEN
# --------------------------------------------------------------------------

ORDEN_ETIQUETAS = [c[0] for c in CLASES] + [ETIQUETA_DEFECTO]


def prioridad(n):
    """Menor = más importante: blogs oficiales, luego lanzamiento > negocio > regulación > investigación."""
    etiqueta = clasificar(n["titulo"], n["resumen"])
    return (n["modo"] != "oficial", ORDEN_ETIQUETAS.index(etiqueta), -n["publicado"].timestamp())


def hora_local(ahora):
    try:
        from zoneinfo import ZoneInfo
        return ahora.astimezone(ZoneInfo("Europe/Madrid")).strftime("%d/%m %H:%M")
    except Exception:
        return ahora.strftime("%d/%m %H:%M UTC")


def linea_noticia(n):
    oficial = "🏛️ " if n["modo"] == "oficial" else ""
    titulo = html.escape(recortar(n["titulo"], 160))
    return (
        f'• {oficial}<a href="{html.escape(n["url"], quote=True)}">{titulo}</a>'
        f' <i>· {html.escape(n["fuente"])}</i>'
    )


def mensajes_resumen(noticias, extra, ahora):
    """Devuelve el resumen como lista de mensajes (cada uno cabe en Telegram)."""
    cabecera = f"🗞️ <b>Resumen de IA · {hora_local(ahora)}</b> — {len(noticias)} noticias"
    if extra:
        cabecera += f" (+{extra} menos relevantes sin mostrar)"
    por_etiqueta = {}
    for n in noticias:
        por_etiqueta.setdefault(clasificar(n["titulo"], n["resumen"]), []).append(n)

    mensajes = []
    actual = cabecera
    for etiqueta in ORDEN_ETIQUETAS:
        grupo = por_etiqueta.get(etiqueta)
        if not grupo:
            continue
        titulo_seccion = f"<b>{etiqueta}</b>"
        bloque = titulo_seccion
        for n in grupo:
            linea = linea_noticia(n)
            if len(actual) + len(bloque) + len(linea) + 4 > MAX_CARACTERES_MENSAJE:
                mensajes.append(actual + ("\n\n" + bloque if bloque != titulo_seccion else ""))
                actual = ""
                bloque = titulo_seccion
            bloque += "\n" + linea
        actual = (actual + "\n\n" if actual else "") + bloque
    if actual:
        mensajes.append(actual)
    return mensajes


# --------------------------------------------------------------------------
# MAIN
# --------------------------------------------------------------------------


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--dry-run", action="store_true", help="no envía nada a Telegram, solo muestra")
    args = parser.parse_args()

    if not args.dry_run and (not IA_BOT_TOKEN or not IA_CHAT_ID):
        print("Faltan IA_BOT_TOKEN y/o IA_CHAT_ID.", file=sys.stderr)
        sys.exit(1)

    estado = cargar_estado()
    cambios = False
    fuentes = leer_fuentes()
    ahora = datetime.now(timezone.utc)
    # Ventana: desde 30 min antes de la última pasada (así no se escapa nada si las
    # pasadas no están igual de espaciadas). Lo ya avisado no se repite.
    if estado.get("ultima_pasada"):
        limite = max(
            datetime.fromisoformat(estado["ultima_pasada"]) - timedelta(minutes=30),
            ahora - timedelta(hours=MAX_VENTANA_HORAS),
        )
    else:
        limite = ahora - timedelta(hours=VENTANA_HORAS)
    pasada_ok = True

    # 1) bajar feeds en paralelo
    with ThreadPoolExecutor(max_workers=HILOS) as pool:
        contenidos = list(pool.map(reintentos.con_reintentos(descargar_feed), fuentes))

    # 2) leer noticias y controlar fuentes que fallan
    todas = []
    for fuente, contenido in zip(fuentes, contenidos):
        nombre = fuente["nombre"]
        noticias = noticias_de_feed(contenido, fuente) if contenido else []
        if noticias:
            if estado["fallos"].pop(nombre, None) is not None:
                cambios = True
            if nombre in estado["fallos_avisados"]:
                estado["fallos_avisados"].remove(nombre)
                cambios = True
            todas.extend(noticias)
        else:
            estado["fallos"][nombre] = estado["fallos"].get(nombre, 0) + 1
            cambios = True

    fallan = [
        n for n, veces in estado["fallos"].items()
        if veces >= FALLOS_PARA_AVISAR and n not in estado["fallos_avisados"]
    ]
    if fallan and estado["iniciado"]:
        lista = "\n".join(f"• {html.escape(f)}" for f in fallan)
        msg = (
            "⚠️ <b>Alertas de IA</b>: estas fuentes han fallado en las últimas pasadas "
            "(revisa la URL en fuentes_ia.txt):\n" + lista
        )
        if args.dry_run:
            print(msg)
            enviado = True
        else:
            enviado = enviar_texto(msg, preview=False)
        if enviado:
            estado["fallos_avisados"].extend(fallan)
            cambios = True

    # 3) filtrar
    ya = set(estado["alertados"])
    memoria = ahora - timedelta(hours=HORAS_MEMORIA_TITULOS)
    titulos_previos = [t for t in estado["titulos"] if datetime.fromisoformat(t["fecha"]) >= memoria]
    vistos_en_ejecucion = set()
    candidatos = []
    for n in todas:
        if n["id"] in ya or n["id"] in vistos_en_ejecucion:
            continue
        if n["publicado"] < limite or n["publicado"] > ahora + timedelta(hours=1):
            continue
        if not pasa_filtro(n):
            continue
        vistos_en_ejecucion.add(n["id"])
        candidatos.append(n)

    # Si una historia sale en varias fuentes a la vez, gana el blog oficial.
    candidatos.sort(key=lambda n: (n["modo"] != "oficial", n["publicado"]))
    aceptados = []
    for n in candidatos:
        if es_repetido(n, titulos_previos, ahora):
            estado["alertados"].append(n["id"])
            cambios = True
            print(f"  [repetido, se omite] {n['fuente']}: {n['titulo']}")
            continue
        reg = registro_titulo(normalizar(n["titulo"]), ahora)
        reg["pendiente"] = True
        titulos_previos.append(reg)
        aceptados.append(n)
    aceptados.sort(key=lambda n: n["publicado"])  # los más antiguos primero
    print(f"Fuentes: {len(fuentes)} · noticias leídas: {len(todas)} · nuevas a avisar: {len(aceptados)}")

    # 4) primera ejecución: no inundar. Se marca lo actual como visto y se avisa de que está activo.
    if not estado["iniciado"]:
        for n in aceptados:
            estado["alertados"].append(n["id"])
        for t in titulos_previos:
            if t.pop("pendiente", None):
                estado["titulos"].append(t)
        msg = (
            "✅ <b>Bot de noticias de IA activo.</b>\n"
            f"Vigilo {len(fuentes)} fuentes y te mandaré un resumen de lo nuevo 4 veces al día."
        )
        if args.dry_run:
            print(msg)
            print(f"(primera ejecución: se marcarían {len(aceptados)} noticias como ya vistas, sin enviarlas)")
            return
        if enviar_texto(msg, preview=False):
            estado["iniciado"] = True
            estado["ultima_pasada"] = ahora.isoformat()
            guardar_estado(estado)
        print(f"Primera ejecución: {len(aceptados)} noticias marcadas como vistas.")
        return

    # 5) enviar el resumen (un solo mensaje, o varios si es muy largo)
    enviados = 0
    if aceptados:
        aceptados.sort(key=prioridad)
        mostrar = aceptados[:MAX_NOTICIAS_POR_PASADA]
        extra = len(aceptados) - len(mostrar)
        mensajes = mensajes_resumen(mostrar, extra, ahora)
        ok = True
        for m in mensajes:
            print(m, "\n")
            if not args.dry_run:
                if not enviar_texto(m, preview=False):
                    ok = False
                    break
                time.sleep(1.2)
        if ok:
            # se marcan todas (también las que no cupieron) para no arrastrarlas a la siguiente pasada
            for n in aceptados:
                estado["alertados"].append(n["id"])
                estado["titulos"].append(registro_titulo(normalizar(n["titulo"]), ahora))
            enviados = len(mostrar)
            cambios = True
        else:
            pasada_ok = False
            print("  [aviso] fallo al enviar el resumen; se reintentará en la próxima pasada")
    else:
        print("Sin noticias nuevas en esta pasada.")

    if pasada_ok:
        estado["ultima_pasada"] = ahora.isoformat()
        cambios = True
    if cambios and not args.dry_run:
        guardar_estado(estado)
    print(f"Listo. Noticias enviadas en el resumen: {enviados}")


if __name__ == "__main__":
    main()
