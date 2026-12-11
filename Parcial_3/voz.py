#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""3er parcial · Parte A (3): INTERFAZ DE VOZ.

  · Voz        voz→texto con SpeechRecognition y texto→voz con pyttsx3 (ambas opcionales).
  · interpretar_orden   convierte lo dictado en una orden: regla, hecho, pregunta, adelante, atrás…
  · Asistente  ejecuta la orden sobre la base de reglas y devuelve texto (pantalla) + frase (voz).

Instalación:  pip install SpeechRecognition pyttsx3 PyAudio
  (Linux: sudo apt install espeak portaudio19-dev;  el reconocimiento de Google necesita internet.)
"""
from __future__ import annotations
import os, queue, re, subprocess, sys, threading
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional, Tuple

_AQUI = Path(__file__).resolve().parent
for _p in (_AQUI.parent, _AQUI):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
from Parcial_3.Arbol_Semantico import (ErrorBase, ErrorSintaxis, Tableau, TableauDemasiadoGrande,  # noqa: E402
                      analizar_base, a_texto, informe_plano, quitar_acentos)
from Parcial_3.inferencia import analizar_meta, informe_adelante, informe_atras  # noqa: E402

try:
    import speech_recognition as sr
except ImportError:  # pragma: no cover
    sr = None
try:
    import pyttsx3
except ImportError:  # pragma: no cover
    pyttsx3 = None

WINDOWS = sys.platform.startswith("win")
# En Windows se usa el sintetizador del sistema (SAPI) vía PowerShell: no depende de pyttsx3 ni de hilos COM.
_PS_HABLAR = r"""
Add-Type -AssemblyName System.Speech
$s = New-Object System.Speech.Synthesis.SpeechSynthesizer
$es = $s.GetInstalledVoices() | Where-Object { $_.Enabled -and $_.VoiceInfo.Culture.Name -like 'es*' } | Select-Object -First 1
if ($es) { $s.SelectVoice($es.VoiceInfo.Name) }
$s.Rate = [int]$env:VOZ_RATE
$s.Speak($env:VOZ_TEXTO)
"""


# ============================ 1. VOZ ==========================================
class VozNoDisponible(Exception):
    """Falta una biblioteca o no hay micrófono: no tiene sentido seguir escuchando."""

class Voz:
    def __init__(self, idioma: str = "es-MX", velocidad: int = 165):
        self.idioma, self.velocidad, self.error_salida = idioma, velocidad, None
        self._cola: "queue.Queue" = queue.Queue()
        self._hilo: Optional[threading.Thread] = None

    entrada_disponible = property(lambda self: sr is not None)
    salida_disponible = property(lambda self: WINDOWS or pyttsx3 is not None)

    # ---- texto → voz (un hilo dueño del motor; así no se bloquea la interfaz) ----
    def _hablar_windows(self, texto: str) -> bool:
        """Habla con SAPI vía PowerShell. True si funcionó; si no, guarda el motivo en error_salida."""
        rate = max(-10, min(10, round((self.velocidad - 165) / 15)))
        try:
            r = subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command", _PS_HABLAR],
                               env={**os.environ, "VOZ_TEXTO": texto, "VOZ_RATE": str(rate)},
                               capture_output=True, text=True, timeout=120, creationflags=0x08000000)
        except (OSError, subprocess.SubprocessError) as e:
            self.error_salida = f"PowerShell: {e}"
            return False
        if r.returncode != 0:
            self.error_salida = f"PowerShell: {(r.stderr or r.stdout).strip()[:300]}"
            return False
        return True

    def _bucle(self):
        motor = None
        try:
            if WINDOWS:
                try:                                            # hilo propio: inicializa COM si hay comtypes
                    import comtypes
                    comtypes.CoInitialize()
                except Exception:  # noqa: BLE001
                    pass
            if pyttsx3 is None:
                raise RuntimeError("pyttsx3 no está instalado")
            motor = pyttsx3.init()
            motor.setProperty("rate", self.velocidad)
            for v in motor.getProperty("voices"):               # prefiere una voz en español
                datos = f"{v.id} {v.name} {getattr(v, 'languages', '')}".lower()
                if any(k in datos for k in ("spanish", "español", "espanol", "es-", "es_", "mexico", "sabina", "helena")):
                    motor.setProperty("voice", v.id)
                    break
        except Exception as e:  # noqa: BLE001
            self.error_salida = str(e)
        while True:
            texto, evento = self._cola.get()
            try:
                if WINDOWS and self._hablar_windows(texto):
                    self.error_salida = None
                elif motor is not None:                         # pyttsx3 (Linux/Mac, o respaldo en Windows)
                    motor.say(texto)
                    motor.runAndWait()
            except Exception as e:  # noqa: BLE001
                self.error_salida = str(e)
            finally:
                evento.set()

    def hablar(self, texto: str, esperar: bool = False) -> bool:
        """Dice `texto` en voz alta. False si no hay ningún motor de voz disponible."""
        if not (WINDOWS or pyttsx3 is not None) or not texto:
            return False
        if self._hilo is None or not self._hilo.is_alive():
            self._hilo = threading.Thread(target=self._bucle, daemon=True)
            self._hilo.start()
        evento = threading.Event()
        self._cola.put((texto, evento))
        if esperar:
            evento.wait(timeout=180)
        return True

    # ---- voz → texto ----
    def escuchar(self, timeout: float = 7, limite: float = 20) -> Tuple[Optional[str], Optional[str]]:
        """(texto, None) si entendió; (None, mensaje) si no. VozNoDisponible si no hay micrófono/biblioteca."""
        if sr is None:
            raise VozNoDisponible("Falta SpeechRecognition: pip install SpeechRecognition PyAudio")
        r = sr.Recognizer()
        try:
            with sr.Microphone() as fuente:
                r.adjust_for_ambient_noise(fuente, duration=0.5)
                audio = r.listen(fuente, timeout=timeout, phrase_time_limit=limite)
        except sr.WaitTimeoutError:
            return None, "No escuché nada."
        except (OSError, AttributeError) as e:                   # sin PyAudio o sin micrófono
            raise VozNoDisponible(f"No pude usar el micrófono: {e}") from e
        try:
            return r.recognize_google(audio, language=self.idioma), None
        except sr.UnknownValueError:
            return None, "No entendí lo que dijiste."
        except sr.RequestError as e:
            return None, f"Falló el reconocimiento de voz (¿hay internet?): {e}"


# ===================== 2. ÓRDENES DICTADAS ====================================
_ARG = {"regla": "regla", "hecho": "hecho", "pregunta": "atras", "meta": "atras", "demuestra": "atras",
        "demuestrame": "atras", "demostrar": "atras"}                # palabra clave → orden (llevan argumento)
_SIN_ARG = [("adelante", "adelante"), ("atras", "atras"), ("tableau", "resolver"), ("resuelve", "resolver"),
            ("resolver", "resolver"), ("satisfacible", "resolver"), ("consistente", "resolver"),
            ("deshaz", "deshacer"), ("deshacer", "deshacer"), ("borra", "borrar"), ("borrar", "borrar"),
            ("limpia", "borrar"), ("reinicia", "borrar"), ("ayuda", "ayuda"), ("salir", "salir"),
            ("adios", "salir"), ("terminar", "salir")]
_LIMPIAR = " ,.:;¿?¡!"

def interpretar_orden(texto: str) -> Tuple[str, str]:
    """Texto dictado → (orden, argumento). Órdenes: regla, hecho, atras, adelante, resolver, leer,
    deshacer, borrar, ayuda, salir, desconocido. «regla/hecho/pregunta/meta» llevan la oración."""
    pal = texto.split()
    ks = [quitar_acentos(p.lower()).strip(_LIMPIAR) for p in pal]
    resto = lambda i: re.sub(r"^(que|:)\s+", "", " ".join(pal[i + 1:]).strip(_LIMPIAR))
    for i, k in enumerate(ks[:4]):                      # «agrega la regla …», «pregunta: …»
        if k in _ARG:
            return _ARG[k], resto(i)
    if any(k in ("lee", "leer", "dime", "muestra", "muestrame", "cuales") for k in ks) and \
            any(k in ("reglas", "hechos", "base") for k in ks):
        return "leer", ""
    for clave, orden in _SIN_ARG:
        if clave in ks:
            return orden, (resto(ks.index(clave)) if orden == "atras" else "")
    return "desconocido", texto.strip()


# ===================== 3. ASISTENTE ===========================================
@dataclass
class Respuesta:
    texto: str                 # para la pantalla
    voz: str                   # para decir en voz alta (corto)
    cmd: str = ""              # orden ejecutada (la interfaz decide en qué pestaña mostrarla)
    cambio: bool = False       # ¿cambió la lista de reglas?
    salir: bool = False

AYUDA = ("Puedes decir o escribir: «regla …» o «hecho …» seguido de la oración; «pregunta …» con lo que quieres "
         "saber; «encadenamiento hacia adelante»; «encadenamiento hacia atrás»; «resolver» (tableau); "
         "«lee las reglas»; «deshacer»; «borra todo»; «salir».")

class Asistente:
    def __init__(self, lineas: Optional[List[str]] = None, sinonimos: str = ""):
        self.lineas, self.sinonimos, self.esperando_meta = list(lineas or []), sinonimos, False

    def _base(self):
        return analizar_base("\n".join(self.lineas), self.sinonimos)

    def procesar(self, orden: str) -> Respuesta:
        orden = orden.strip()
        if not orden:
            return Respuesta("", "No escuché ninguna orden.")
        if self.esperando_meta:                          # la orden anterior fue «pregunta» sin meta
            self.esperando_meta = False
            if quitar_acentos(orden.lower()).strip(_LIMPIAR) in ("cancelar", "cancela", "nada"):
                return Respuesta("Cancelado.", "Cancelado.")
            return self.consultar_meta(orden)
        cmd, arg = interpretar_orden(orden)
        if cmd in ("regla", "hecho"):
            return self._agregar(cmd, arg)
        if cmd == "atras":
            return self.consultar_meta(arg)
        if cmd == "salir":
            return Respuesta("Hasta luego.", "Hasta luego.", cmd, salir=True)
        if cmd == "ayuda":
            return Respuesta(AYUDA, "Puedes dictar reglas, hechos o preguntas. Di regla, hecho, pregunta, adelante, atrás o resolver.", cmd)
        if cmd == "borrar":
            self.lineas.clear()
            return Respuesta("Base borrada.", "Borré todas las reglas y hechos.", cmd, True)
        if cmd == "deshacer":
            if not self.lineas:
                return Respuesta("No hay nada que deshacer.", "No hay nada que deshacer.", cmd)
            quitada = self.lineas.pop()
            return Respuesta(f"Quitada: «{quitada}»", f"Quité: {quitada}", cmd, True)
        if cmd == "desconocido":
            return Respuesta(f"No entendí «{arg}». {AYUDA}", "No entendí. Di ayuda para conocer las órdenes.", cmd)
        if not self.lineas:
            return Respuesta("Todavía no hay reglas ni hechos.", "Primero dime algunas reglas y hechos.", cmd)
        try:
            items, reg = self._base()
        except ErrorBase as e:
            return Respuesta("\n".join(e.errores), "No pude interpretar las reglas; revisa la pantalla.", cmd)
        if cmd == "leer":
            return Respuesta("\n".join(f"{it.numero}. {it.texto}" for it in items),
                             f"Hay {len(items)} reglas y hechos. " + " ".join(f"{it.numero}: {it.texto}." for it in items), cmd)
        if cmd == "adelante":
            texto, voz = informe_adelante(items, reg)
            return Respuesta(texto, voz, cmd)
        # resolver (tableau del 2do parcial)
        try:
            tab = Tableau([it.formula for it in items])
            tab.completar()
            texto = informe_plano("\n".join(self.lineas), self.sinonimos)
        except TableauDemasiadoGrande as e:
            return Respuesta(str(e), "El tableau es demasiado grande.", cmd)
        voz = ("Las reglas son consistentes: existe una forma de que todas sean verdaderas a la vez."
               if tab.satisfacible() else "Las reglas son contradictorias: no pueden ser verdaderas a la vez.")
        return Respuesta(texto, voz, cmd)

    def _agregar(self, tipo: str, oracion: str) -> Respuesta:
        if not oracion:
            return Respuesta(f"Falta la oración. Ejemplo: «{tipo} si llueve entonces hay nubes».",
                             f"Dime la {tipo} completa.", tipo)
        try:
            items, _ = analizar_base("\n".join(self.lineas + [oracion]), self.sinonimos)
        except ErrorBase as e:
            return Respuesta(f"No pude interpretar «{oracion}»: {e.errores[-1]}",
                             "No pude interpretar eso. Intenta decirlo de otra forma.", tipo)
        self.lineas.append(oracion)
        return Respuesta(f"Agregado ({tipo} {len(items)}): «{oracion}»  ⇒  {a_texto(items[-1].formula)}",
                         f"Listo, agregué {'el hecho' if tipo == 'hecho' else 'la regla'}: {oracion}.", tipo, True)

    def consultar_meta(self, meta: str) -> Respuesta:
        """Encadenamiento hacia atrás. Sin meta, la pide y toma la siguiente frase como meta."""
        if not meta.strip():
            self.esperando_meta = True
            return Respuesta("¿Cuál es la meta? (dila o escríbela; «cancelar» para salir)", "¿Cuál es tu pregunta?", "atras")
        if not self.lineas:
            return Respuesta("Todavía no hay reglas ni hechos.", "Primero dime algunas reglas y hechos.", "atras")
        try:
            items, reg = self._base()
            metas = analizar_meta(meta, reg)
        except ErrorBase as e:
            return Respuesta("\n".join(e.errores), "No pude interpretar las reglas; revisa la pantalla.", "atras")
        except ErrorSintaxis as e:
            return Respuesta(f"No pude interpretar la meta «{meta}»: {e}", "No pude interpretar la pregunta.", "atras")
        texto, voz = informe_atras(items, reg, metas)
        return Respuesta(texto, voz, "atras")
    