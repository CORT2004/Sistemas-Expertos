#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""3er parcial: tableaux (2do parcial) + encadenamiento adelante/atrás + interfaz de voz.
  python app_3er_parcial.py             interfaz gráfica (pestañas nuevas: Adelante, Atrás, Voz)
  python app_3er_parcial.py --voz       conversación por micrófono y altavoz, en consola
  python app_3er_parcial.py --consola   el mismo asistente, escribiendo las órdenes
  python app_3er_parcial.py --demo      ejemplos de encadenamiento en consola
  python app_3er_parcial.py --pruebas   pruebas automáticas
Requiere tableaux.py (2do parcial) en esta carpeta o en la carpeta padre."""
from __future__ import annotations
import queue, random, sys, threading
from pathlib import Path

_AQUI = Path(__file__).resolve().parent
for _p in (_AQUI.parent, _AQUI):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
from Parcial_3.Arbol_Semantico import (Aplicacion, EJEMPLOS, Regla, _aleatoria, _modelos_tabla, a_texto,  # noqa: E402
                      analizar_base, atomos_de, tk)
from Parcial_3.inferencia import (analizar_meta, clausulas_de, demostrar, encadenar_adelante,  # noqa: E402
                        informe_adelante, informe_atras)
from Parcial_3.voz import Asistente, Voz, VozNoDisponible, interpretar_orden  # noqa: E402

try:
    from tkinter import ttk
except ImportError:  # pragma: no cover
    ttk = None


# ======================= 1. EJEMPLOS Y DEMO ===================================
# (nombre, reglas, meta, veredicto esperado: si / no / indeterminado)
EJEMPLOS3 = [
    ("A. Cadena hacia adelante y meta alcanzable",
     "Hoy es lunes\nSi hoy es lunes entonces estoy despierto\n"
     "Si estoy despierto y tengo transporte entonces voy a trabajar\nTengo transporte", "¿Voy a trabajar?", "si"),
    ("B. Modus tollens (la regla funciona al revés)",
     "Si llueve entonces hay nubes\nNo hay nubes\nSi no llueve entonces salgo a correr", "¿Salgo a correr?", "si"),
    ("C. Se demuestra lo contrario",
     "Si llueve entonces hay nubes\nNo hay nubes", "¿Llueve?", "no"),
    ("D. No se puede decidir (afirmar el consecuente)",
     "Si llueve entonces hay nubes\nHay nubes", "¿Llueve?", "indeterminado"),
    ("E. Se sigue lógicamente, pero no por encadenamiento (razonamiento por casos)",
     "Hace sol o llueve\nSi hace sol entonces voy al parque\nSi llueve entonces voy al parque", "¿Voy al parque?", "indeterminado"),
]

def demo():
    for nombre, reglas, meta, _ in EJEMPLOS3:
        items, reg = analizar_base(reglas)
        print("=" * 78 + f"\n{nombre}\n" + "=" * 78)
        print("\n".join(f"R{i.numero}. {i.texto}" for i in items) + "\n")
        print(informe_adelante(items, reg)[0] + "\n")
        print(informe_atras(items, reg, analizar_meta(meta, reg))[0] + "\n")


# ======================= 2. CONSOLA / VOZ =====================================
def bucle(voz):
    """Asistente en consola. Con `voz` (Voz) escucha por micrófono y responde hablando."""
    asist = Asistente()
    print("Asistente de lógica proposicional. Di o escribe «ayuda» para ver las órdenes; «salir» termina.")
    if voz:
        voz.hablar("Hola. Dime una regla, un hecho o una pregunta.", esperar=True)
    while True:
        if voz:
            print("🎤 Escuchando…")
            try:
                texto, err = voz.escuchar()
            except VozNoDisponible as e:
                print("⚠", e)
                return
            if err:
                print("⚠", err)
                continue
            print("Tú:", texto)
        else:
            try:
                texto = input("› ")
            except (EOFError, KeyboardInterrupt):
                break
        r = asist.procesar(texto)
        print(r.texto + "\n")
        if voz:
            voz.hablar(r.voz, esperar=True)
        if r.salir:
            break


# ======================= 3. INTERFAZ GRÁFICA ==================================
class Aplicacion3(Aplicacion):
    """La interfaz del 2do parcial + pestañas de encadenamiento y voz. El Asistente trabaja
    sobre el mismo cuadro de reglas (se sincroniza antes y después de cada orden)."""

    def __init__(self):
        super().__init__()
        self.title("Tableaux · Encadenamiento · Voz  (3er parcial)")
        self.voz, self.asist, self.cola, self.escuchando = Voz(), Asistente(), queue.Queue(), False
        self.hablar_var = tk.BooleanVar(value=True)

        self.tab_ade, barra, self.txt_ade = self._marco("Encadenamiento adelante")
        ttk.Button(barra, text="▶ Encadenar hacia adelante", command=lambda: self._orden("adelante")).pack(side="left")

        self.tab_atr, barra, self.txt_atr = self._marco("Encadenamiento atrás")
        ttk.Label(barra, text="Meta:").pack(side="left")
        self.ent_meta = ttk.Entry(barra, width=48)
        self.ent_meta.pack(side="left", padx=4)
        self.ent_meta.insert(0, "¿Voy a trabajar?")
        self.ent_meta.bind("<Return>", lambda e: self._meta())
        ttk.Button(barra, text="Demostrar", command=self._meta).pack(side="left")
        ttk.Button(barra, text="🎤 Preguntar por voz", command=self._pregunta_voz).pack(side="left", padx=4)

        self.tab_voz, barra, self.txt_voz = self._marco("Voz")
        ttk.Button(barra, text="🎤 Hablar", command=lambda: self._escuchar()).pack(side="left")
        ttk.Checkbutton(barra, text="Responder en voz", variable=self.hablar_var).pack(side="left", padx=6)
        self.ent_orden = ttk.Entry(barra, width=46)
        self.ent_orden.pack(side="left", padx=4)
        self.ent_orden.bind("<Return>", lambda e: self._escrita())
        ttk.Button(barra, text="Enviar orden escrita", command=self._escrita).pack(side="left")
        if not (self.voz.entrada_disponible and self.voz.salida_disponible):
            self._log("Aviso", "Faltan bibliotecas de voz (pip install SpeechRecognition pyttsx3 PyAudio). "
                               "Puedes escribir las órdenes en el cuadro de arriba.")
        self._log("Asistente", "Di, por ejemplo: «regla si llueve entonces hay nubes», «hecho llueve», "
                               "«pregunta hay nubes», «encadenamiento hacia adelante». Di «ayuda» para ver todo.")
        self.after(150, self._revisar_cola)

    # ---- construcción ----
    def _marco(self, titulo):
        marco = ttk.Frame(self.nb)
        barra = ttk.Frame(marco, padding=6)
        barra.pack(fill="x")
        txt = tk.Text(marco, wrap="word", padx=10, pady=8, font=("TkFixedFont", 11))
        sb = ttk.Scrollbar(marco, command=txt.yview)
        txt.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        txt.pack(fill="both", expand=True)
        self.nb.add(marco, text=titulo)
        return marco, barra, txt

    @staticmethod
    def _poner(txt, contenido):
        txt.delete("1.0", "end")
        txt.insert("1.0", contenido)

    def _log(self, quien, texto):
        self.txt_voz.insert("end", f"{quien}: {texto}\n\n")
        self.txt_voz.see("end")

    # ---- órdenes ----
    def _sync_in(self):
        self.asist.lineas = [l.strip() for l in self.txt_reglas.get("1.0", "end").splitlines() if l.strip()]
        self.asist.sinonimos = self.txt_sin.get("1.0", "end")

    def _ejecutar(self, fn):
        self._sync_in()
        resp = fn()
        if resp.cambio:
            self._cargar("\n".join(self.asist.lineas), self.txt_sin.get("1.0", "end").strip(), self.caso)
        destino = {"adelante": (self.txt_ade, self.tab_ade), "atras": (self.txt_atr, self.tab_atr)}.get(resp.cmd)
        if destino and not self.asist.esperando_meta:
            self._poner(destino[0], resp.texto)
            self.nb.select(destino[1])
        if resp.cmd == "resolver":
            self._log("Asistente", resp.voz)
            self._avanzar(True)
        else:
            self._log("Asistente", resp.voz if destino else resp.texto)
        return resp

    def _orden(self, texto):
        return self._ejecutar(lambda: self.asist.procesar(texto))

    def _escrita(self):
        texto = self.ent_orden.get().strip()
        if texto:
            self.ent_orden.delete(0, "end")
            self._log("Tú", texto)
            self._decir(self._orden(texto).voz)

    def _meta(self):
        meta = self.ent_meta.get().strip()
        self._log("Tú", f"pregunta {meta}")
        self._decir(self._ejecutar(lambda: self.asist.consultar_meta(meta)).voz)

    def _pregunta_voz(self):
        self.asist.esperando_meta = True
        self._escuchar("¿Cuál es tu pregunta?")

    # ---- voz (los hilos no tocan Tk: todo vuelve por la cola) ----
    def _decir(self, texto):
        if self.hablar_var.get():
            self.voz.hablar(texto)

    def _escuchar(self, decir=None):
        if self.escuchando:
            return
        self.escuchando = True
        self.estado.set("🎤 Escuchando…")
        threading.Thread(target=self._hilo_escuchar, args=(decir if self.hablar_var.get() else None,), daemon=True).start()

    def _hilo_escuchar(self, decir):
        try:
            if decir:
                self.voz.hablar(decir, esperar=True)
            texto, err = self.voz.escuchar()
            self.cola.put(("oido", texto, err))
        except VozNoDisponible as e:
            self.cola.put(("fatal", None, str(e)))

    def _revisar_cola(self):
        try:
            while True:
                tipo, texto, err = self.cola.get_nowait()
                self.escuchando = False
                if tipo == "fatal" or err:
                    self.asist.esperando_meta = False
                    self._log("⚠", err)
                    self.estado.set(err)
                    if tipo != "fatal":
                        self._decir(err)
                    continue
                self._log("Tú", texto)
                resp = self._orden(texto)
                if self.asist.esperando_meta:                    # pidió la meta: la dice y vuelve a escuchar
                    self._escuchar(resp.voz)
                else:
                    self._decir(resp.voz)
                    self.estado.set("Listo.")
        except queue.Empty:
            pass
        err = self.voz.error_salida                              # la voz de salida falló: avisar en pantalla
        if err and err != getattr(self, "_err_voz", None):
            self._err_voz = err
            self._log("⚠ Voz", f"No pude reproducir el audio: {err}")
        self.after(150, self._revisar_cola)


# ======================= 4. PRUEBAS ===========================================
def ejecutar_pruebas() -> int:
    fallos = 0

    def ok(cond, desc):
        nonlocal fallos
        print(("  ✓ " if cond else "  ✗ ") + desc)
        fallos += not cond

    def veredicto(reglas, meta):
        items, reg = analizar_base(reglas)
        metas = analizar_meta(meta, reg)
        cls = clausulas_de(items)
        if all(demostrar(m, cls).ok for m in metas):
            return "si"
        return "no" if any(demostrar((a, not s), cls).ok for a, s in metas) else "indeterminado"

    print("1) Encadenamiento hacia atrás y hacia adelante (ejemplos)")
    for nombre, reglas, meta, esp in EJEMPLOS3:
        ok(veredicto(reglas, meta) == esp, f"{nombre} → {esp}")
    items, reg = analizar_base(EJEMPLOS3[0][1])
    res = encadenar_adelante(items)
    ok([d.regla for d in res.disparos] == [1, 2, 4, 3] and not res.contradiccion,
       "adelante: orden de disparo R1, R2, R4, R3")
    texto, _ = informe_adelante(items, reg)
    ok("se dispara porque" in texto and "voy a trabajar" in texto.lower(), "el informe explica por qué se dispara cada regla")
    items, reg = analizar_base("Si llueve entonces hay nubes\nLlueve\nNo hay nubes")
    ok(encadenar_adelante(items).contradiccion is not None, "adelante detecta contradicciones")
    items, reg = analizar_base(EJEMPLOS3[4][1])
    texto, _ = informe_atras(items, reg, analizar_meta("¿Voy al parque?", reg))
    ok("consecuencia lógica" in texto, "atrás avisa cuando la meta se sigue por casos (tableau)")

    print("\n2) Órdenes dictadas")
    casos = [("regla si llueve entonces hay nubes", ("regla", "si llueve entonces hay nubes")),
             ("agrega el hecho llueve", ("hecho", "llueve")),
             ("Pregunta: ¿voy a trabajar?", ("atras", "voy a trabajar")),
             ("encadenamiento hacia adelante", ("adelante", "")),
             ("encadenamiento hacia atrás", ("atras", "")),
             ("resuelve el tableau", ("resolver", "")), ("lee las reglas", ("leer", "")),
             ("borra todo", ("borrar", "")), ("salir", ("salir", "")),
             ("regla si llueve entonces no puedo salir", ("regla", "si llueve entonces no puedo salir"))]
    for dicho, esp in casos:
        ok(interpretar_orden(dicho) == esp, f"«{dicho}» → {esp[0]}")
    ok(interpretar_orden("hola qué tal")[0] == "desconocido", "frase desconocida")

    print("\n3) Diálogo con el asistente")
    a = Asistente()
    for dicho in ("regla si llueve entonces hay nubes", "hecho llueve"):
        a.procesar(dicho)
    ok(len(a.lineas) == 2, "agrega reglas y hechos")
    ok("q = V" in a.procesar("encadenamiento hacia adelante").texto, "deduce q = V")
    ok(a.procesar("pregunta hay nubes").texto.count("SÍ, se puede demostrar") == 1, "responde la pregunta")
    r = a.procesar("pregunta")
    ok(a.esperando_meta and "meta" in r.texto.lower(), "pide la meta si no se dijo")
    ok("SÍ" in a.procesar("hay nubes").texto and not a.esperando_meta, "toma la siguiente frase como meta")
    a.procesar("regla si llueve")
    ok(len(a.lineas) == 2, "rechaza una regla mal formada sin guardarla")
    a.procesar("deshacer")
    ok(len(a.lineas) == 1, "deshacer quita la última línea")

    print("\n4) Pruebas aleatorias: lo que se deduce es verdad en todos los modelos")
    rng, malos = random.Random(11), 0
    for _ in range(300):
        fs = [_aleatoria(rng, list("pqrs"), 3) for _ in range(rng.randint(1, 4))]
        items = [Regla(i + 1, a_texto(f), f) for i, f in enumerate(fs)]
        at = sorted(set().union(*map(atomos_de, fs)))
        modelos, cls = _modelos_tabla(fs, at), clausulas_de(items)
        res = encadenar_adelante(items)
        if res.contradiccion:
            malos += bool(modelos)
        else:
            malos += any(dict(zip(at, m))[x] != v for x, v in res.valores.items() for m in modelos)
        for x in at:
            for v in (True, False):
                if demostrar((x, v), cls).ok:
                    malos += any(dict(zip(at, m))[x] != v for m in modelos)
    ok(malos == 0, f"300 casos aleatorios, adelante y atrás ({malos} discrepancias)")
    print("\n" + ("TODAS LAS PRUEBAS PASARON ✓" if fallos == 0 else f"HAY {fallos} PRUEBA(S) FALLIDA(S) ✗"))
    return 1 if fallos else 0


# ================================ MAIN ========================================
def main():
    a = sys.argv[1:]
    if "--pruebas" in a:
        sys.exit(ejecutar_pruebas())
    if "--demo" in a:
        demo()
    elif "--consola" in a:
        bucle(None)
    elif "--voz" in a:
        v = Voz()
        if not (v.entrada_disponible and v.salida_disponible):
            print("Aviso: faltan bibliotecas de voz (pip install SpeechRecognition pyttsx3 PyAudio).")
        bucle(v)
    elif tk is None:
        sys.exit("No se encontró tkinter. Usa --consola, --voz o --demo.")
    else:
        Aplicacion3().mainloop()


if __name__ == "__main__":
    main()