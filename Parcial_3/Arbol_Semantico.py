#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Tableaux semánticos (lógica proposicional) con lenguaje natural en español.
  python tableaux.py            interfaz gráfica      --demo       ejemplos en consola
  python tableaux.py --pruebas  pruebas automáticas
Los casos se guardan en historial_tableaux.json (junto a este archivo)."""
from __future__ import annotations
import itertools, json, random, re, sys, tempfile, unicodedata
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Dict, List, Optional

try:  # la interfaz es opcional: el motor funciona sin tkinter
    import tkinter as tk
    from tkinter import font as tkfont, messagebox, simpledialog, ttk
except ImportError:  # pragma: no cover
    tk = None
sys.setrecursionlimit(5000)
HISTORIAL = Path(__file__).with_name("historial_tableaux.json")

# ============================ 1. FÓRMULAS =====================================
# ("var","p") · ("not",f) · ("and"|"or"|"imp"|"iff", f1, f2)
VAR, NOT, AND, OR, IMP, IFF = "var", "not", "and", "or", "imp", "iff"
SIMBOLO = {AND: "∧", OR: "∨", IMP: "→", IFF: "↔"}
Not = lambda a: (NOT, a)
And, Or, Imp, Iff = (lambda a, b, o=o: (o, a, b) for o in (AND, OR, IMP, IFF))
es_literal = lambda f: f[0] == VAR or (f[0] == NOT and f[1][0] == VAR)

def a_texto(f) -> str:
    """Fórmula → texto con paréntesis mínimos (∧ y ∨ son asociativos)."""
    op = f[0]
    if op == VAR:
        return f[1]
    if op == NOT:
        return "¬" + (a_texto(f[1]) if f[1][0] in (VAR, NOT) else f"({a_texto(f[1])})")
    env = lambda x: a_texto(x) if x[0] in (VAR, NOT) or (x[0] == op and op in (AND, OR)) else f"({a_texto(x)})"
    return f"{env(f[1])} {SIMBOLO[op]} {env(f[2])}"

def atomos_de(f) -> set:
    return {f[1]} if f[0] == VAR else set().union(*map(atomos_de, f[1:]))

def evaluar(f, v: Dict[str, bool]) -> bool:
    if f[0] == VAR:
        return v.get(f[1], False)
    if f[0] == NOT:
        return not evaluar(f[1], v)
    a, b = evaluar(f[1], v), evaluar(f[2], v)
    return {AND: a and b, OR: a or b, IMP: (not a) or b, IFF: a == b}[f[0]]


# ===================== 2. LENGUAJE NATURAL → FÓRMULAS =========================
class ErrorSintaxis(Exception):
    pass

class ErrorBase(Exception):
    def __init__(self, errores: List[str]):
        super().__init__("\n".join(errores))
        self.errores = errores


quitar_acentos = lambda t: "".join(c for c in unicodedata.normalize("NFD", t) if unicodedata.category(c) != "Mn")
clave_atomo = lambda t: " ".join(quitar_acentos(t.lower()).split())

def tokenizar(texto: str) -> List[str]:
    t = texto.lower()
    for a, b in (("<->", " ↔ "), ("<=>", " ↔ "), ("->", " → "), ("=>", " → ")):
        t = t.replace(a, b)
    t = re.sub(r"[¡!¿?.:\"“”«»]", " ", t).replace(";", ",")
    for s, r in (("(", " ( "), (")", " ) "), (",", " , "), ("↔", " ↔ "), ("→", " → "), ("¬", " no "),
                 ("~", " no "), ("∧", " y "), ("&", " y "), ("∨", " o "), ("|", " o ")):
        t = t.replace(s, r)
    return t.split()


# Palabras clave (sin acentos). Tablas de infijos: (secuencia, tipo), la más larga primero.
_seq = lambda *fr: [tuple(f.split()) for f in fr]
_tabla = lambda *pares: sorted([(s, t) for fr, t in pares for s in _seq(*fr)], key=lambda x: -len(x[0]))
NEG = _seq("no es cierto que", "no es verdad que", "es falso que", "no ocurre que", "no sucede que",
           "no es el caso que", "no se cumple que")
AFIRM = _seq("es cierto que", "es verdad que")
INICIO_COND = _seq("si", "cuando", "siempre que", "en caso de que")
BICOND = _tabla((("si y solo si", "si y solamente si", "si y unicamente si", "cuando y solo cuando", "sii", "ssi", "↔"), "iff"))
# dir: A m B = A→B · inv: A m B = B→A · salvo: A m B = ¬B→A
IMPL = _tabla((("solo si", "solamente si", "implica que", "implica", "→"), "dir"),
              (("si", "cuando", "siempre que", "en caso de que"), "inv"),
              (("a menos que", "salvo que", "excepto que"), "salvo"))
RESERVADAS = {"entonces", "sii", "ssi", "→", "↔", "(", ")", "ni"}

class RegistroAtomos:
    """Asigna una letra a cada proposición simple y recuerda su significado."""
    ABC = "pqrstuvwxyzabcdefghijklmno"

    def __init__(self, sinonimos=()):
        self.letra_de, self.frases, self.orden = {}, {}, []
        self.alias = {clave_atomo(a): clave_atomo(b) for a, b in sinonimos}

    def obtener(self, tokens: List[str]) -> str:
        texto = " ".join(tokens)
        k = clave_atomo(texto)
        for _ in range(5):                       # cadenas de sinónimos
            k = self.alias.get(k, k)
        if k not in self.letra_de:
            libre = (self.ABC[n % 26] + (str(n // 26) if n >= 26 else "") for n in itertools.count())
            letra = k if len(k) == 1 and k.isalpha() and k not in "yoeu" and k not in self.orden \
                else next(l for l in libre if l not in self.orden)
            self.letra_de[k], self.frases[letra] = letra, []
            self.orden.append(letra)
        letra = self.letra_de[k]
        if clave_atomo(texto) not in map(clave_atomo, self.frases[letra]):
            self.frases[letra].append(texto)
        return letra

    def significado(self, letra: str) -> str:
        return " / ".join(f[:1].upper() + f[1:] for f in self.frases[letra])

def parsear_sinonimos(texto: str):
    pares = [tuple(x.strip() for x in l.split("=", 1)) for l in texto.splitlines() if "=" in l]
    return [p for p in pares if all(p)]

def _profundidad(toks):  # profundidad de paréntesis de cada token
    d, res = 0, []
    for t in toks:
        d -= t == ")"
        res.append(d)
        d += t == "("
    return res

def _recortar(toks):  # quita comas sobrantes en los extremos
    while toks and toks[0] == ",":
        toks = toks[1:]
    while toks and toks[-1] == ",":
        toks = toks[:-1]
    return toks

def _pref(ks, seqs) -> int:  # longitud de la secuencia con que empieza ks (0 si ninguna)
    return next((len(s) for s in seqs if tuple(ks[:len(s)]) == s), 0)

def _hallar(ks, prof, tabla):  # primer infijo fuera de paréntesis: (índice, longitud, tipo)
    for i in range(1, len(ks)):
        for s, t in tabla if prof[i] == 0 else ():
            if tuple(ks[i:i + len(s)]) == s:
                return i, len(s), t

def _es_y(ks, i):
    return ks[i] in ("y", "pero", "ademas") or (ks[i] == "e" and i + 1 < len(ks) and (
        ks[i + 1].startswith("i") or (ks[i + 1].startswith("hi") and not ks[i + 1].startswith("hie"))))

def _es_o(ks, i):
    return ks[i] == "o" or (ks[i] == "u" and i + 1 < len(ks) and ks[i + 1].startswith(("o", "ho")))

def _plegar(op, fs):  # asocia a la izquierda
    res = fs[0]
    for f in fs[1:]:
        res = op(res, f)
    return res

def _partir(toks, cortes, saltar_bien=False):  # divide en los índices dados (sin incluirlos)
    partes, ini = [], 0
    for i in cortes:
        partes.append(toks[ini:i])
        ini = i + 1 + (saltar_bien and ini < len(toks) - 1 and quitar_acentos(toks[i + 1]) == "bien")
    return partes + [toks[ini:]]

class Analizador:
    """Oración → fórmula. Precedencia (menor→mayor): ↔ < → < o < y < no.
    Se divide por el conectivo de menor precedencia fuera de paréntesis, de forma recursiva."""

    def __init__(self, registro: RegistroAtomos):
        self.reg = registro

    def analizar(self, oracion: str):
        toks = tokenizar(oracion)
        if not toks:
            raise ErrorSintaxis("la oración está vacía")
        for i, d in enumerate(_profundidad(toks)):
            if d < 0 or (toks[i] == ")" and d < 0):
                raise ErrorSintaxis("hay un paréntesis «)» sin su «(»")
        if toks.count("(") != toks.count(")"):
            raise ErrorSintaxis("falta cerrar un paréntesis")
        return self._formula(toks)

    def _formula(self, toks):
        F = self._formula
        toks = _recortar(toks)
        if not toks:
            raise ErrorSintaxis("falta una proposición junto a un conectivo o a una coma")
        prof = _profundidad(toks)
        while toks[0] == "(" and toks[-1] == ")" and all(p > 0 for p in prof[1:-1]):   # paréntesis envolventes
            toks = _recortar(toks[1:-1])
            if not toks:
                raise ErrorSintaxis("hay paréntesis vacíos")
            prof = _profundidad(toks)
        ks = [quitar_acentos(t) for t in toks]

        n = _pref(ks, NEG)                                       # «no es cierto que …»
        if n:
            return Not(F(toks[n:]))
        n = _pref(ks, AFIRM)
        if n:
            return F(toks[n:])
        r = _hallar(ks, prof, BICOND)                            # ↔
        if r:
            return Iff(F(toks[:r[0]]), F(toks[r[0] + r[1]:]))
        n = _pref(ks, INICIO_COND)                               # → «si … entonces …»
        if n:
            return self._cond_prefijo(toks, ks, prof, n)
        r = _hallar(ks, prof, IMPL)
        if r:
            i, n, t = r
            izq, der = F(toks[:i]), F(toks[i + n:])
            return Imp(izq, der) if t == "dir" else Imp(der, izq) if t == "inv" else Imp(Not(der), izq)

        for es, op in ((_es_o, Or), (_es_y, And)):               # ∨ y luego ∧ (las comas enumeran)
            idx = [i for i in range(len(ks)) if prof[i] == 0 and es(ks, i)]
            if op is Or and idx and idx[0] == 0:
                if len(idx) > 1:                                 # «O llueve o nieva»
                    return F(toks[1:])
                raise ErrorSintaxis("la «o» no tiene nada a su izquierda")
            if idx:
                ady = {i + d for i in idx for d in (-1, 1)}
                cortes = sorted(idx + [i for i, t in enumerate(toks) if t == "," and prof[i] == 0 and i not in ady])
                return _plegar(op, [F(p) for p in _partir(toks, cortes, op is Or)])

        if ks[0] in ("ni", "no"):                                # «ni A ni B», «no A», «no A ni B»
            ini = ks[0] == "ni"
            resto = toks if ini else toks[1:]
            pr = _profundidad(resto)
            idx = [i for i, k in enumerate([quitar_acentos(t) for t in resto]) if pr[i] == 0 and k == "ni"]
            if idx or ini:
                return _plegar(And, [Not(F(p)) for p in _partir(resto, idx)[ini:]])
            return Not(F(resto))
        return self._atomo(toks)

    def _cond_prefijo(self, toks, ks, prof, n0):
        """«Si A entonces B», «Si A, B», «Cuando A, B», «Siempre que A, B»."""
        nivel = 1
        for j in range(n0, len(ks)):
            if prof[j]:
                continue
            nivel += ks[j] == "si" and ks[j - 1] not in ("solo", "solamente")   # condicional anidado
            if ks[j] == "entonces":
                nivel -= 1
                if nivel == 0:
                    return Imp(self._formula(toks[n0:j]), self._formula(toks[j + 1:]))
        j = next((j for j in range(n0, len(toks)) if toks[j] == "," and prof[j] == 0), None)   # sin «entonces»
        if j is None:
            raise ErrorSintaxis("después de «si …» falta «entonces» (o una coma que separe la consecuencia)")
        return Imp(self._formula(toks[n0:j]), self._formula(toks[j + 1:]))

    def _atomo(self, toks):
        """Proposición simple; un «no» interno («Beto no va») niega el átomo afirmativo."""
        toks = [t for t in toks if t != ","]
        ks = [quitar_acentos(t) for t in toks]
        if any(k in RESERVADAS for k in ks):
            raise ErrorSintaxis(f"no pude interpretar «{' '.join(toks)}» (conectivo mal colocado)")
        base = [t for t, k in zip(toks, ks) if k != "no"]
        if not base:
            raise ErrorSintaxis("hay un «no» sin proposición")
        f = (VAR, self.reg.obtener(base))
        return Not(f) if ks.count("no") % 2 else f

@dataclass
class Regla:
    numero: int
    texto: str
    formula: tuple

def analizar_base(texto_reglas: str, texto_sinonimos: str = ""):
    """Una oración por línea (también separa por «. »; «#» comenta). → (reglas, registro)."""
    reg = RegistroAtomos(parsear_sinonimos(texto_sinonimos))
    analizador, items, errores = Analizador(reg), [], []
    for n, linea in enumerate(texto_reglas.splitlines(), 1):
        if linea.strip().startswith("#"):
            continue
        for oracion in filter(None, (o.strip() for o in re.split(r"\.\s+|\.$", linea.strip()))):
            try:
                items.append(Regla(len(items) + 1, oracion, analizador.analizar(oracion)))
            except ErrorSintaxis as e:
                errores.append(f"Línea {n}: «{oracion}» → {e}")
    if errores or not items:
        raise ErrorBase(errores or ["No hay reglas ni hechos que analizar."])
    return items, reg


# ===================== 3. MOTOR DE TABLEAUX ===================================
def regla_de_expansion(f):
    """(nombre, tipo, alternativas) o None si f es literal. α: una alternativa; β: bifurca."""
    neg = f[0] == NOT
    g = f[1] if neg else f
    if g[0] == VAR:
        return None
    if g[0] == NOT:
        return "¬¬", "α", [[g[1]]]
    a, b = g[1], g[2]
    if neg:
        return {AND: ("¬∧", "β", [[Not(a)], [Not(b)]]), OR: ("¬∨", "α", [[Not(a), Not(b)]]),
                IMP: ("¬→", "α", [[a, Not(b)]]), IFF: ("¬↔", "β", [[a, Not(b)], [Not(a), b]])}[g[0]]
    return {AND: ("∧", "α", [[a, b]]), OR: ("∨", "β", [[a], [b]]), IMP: ("→", "β", [[Not(a)], [b]]),
            IFF: ("↔", "β", [[a, b], [Not(a), Not(b)]])}[g[0]]

@dataclass(eq=False)
class Nodo:
    id: int
    formula: tuple
    padre: Optional["Nodo"]
    origen: str
    premisa: bool = False
    hijos: List["Nodo"] = field(default_factory=list)
    aplicado: bool = False      # ya se le aplicó su regla
    cerrado: bool = False       # hoja cerrada (✕)
    choque: Optional[str] = None

@dataclass
class Rama:
    numero: int
    cerrada: bool
    choque: Optional[str]
    asignacion: Dict[str, bool]
    libres: List[str]           # átomos ausentes: V o F indistintamente
    verificada: bool

class TableauDemasiadoGrande(Exception):
    pass

class Tableau:
    """Tableau de un conjunto de fórmulas que se suponen verdaderas."""
    MAX_NODOS = 2500

    def __init__(self, formulas: List[tuple]):
        self.formulas, self.nodos, self.bitacora, self._pasos = list(formulas), [], [], 0
        padre = None
        for i, f in enumerate(self.formulas, 1):
            padre = self._nuevo(padre, f, f"Premisa {i}", True)
        self.raiz = self.nodos[0]
        self._revisar_cierre(padre)
        self.terminado = self.siguiente_nodo() is None
        if self.terminado:
            self.bitacora.append("Las premisas ya son solo literales: no hay nada que expandir.")

    def _nuevo(self, padre, formula, origen, premisa=False) -> Nodo:
        n = Nodo(len(self.nodos) + 1, formula, padre, origen, premisa)
        self.nodos.append(n)
        if padre:
            padre.hijos.append(n)
        return n

    def hojas(self, desde: Optional[Nodo] = None) -> List[Nodo]:
        res, pila = [], [desde or self.raiz]
        while pila:
            n = pila.pop()
            pila.extend(reversed(n.hijos)) if n.hijos else res.append(n)
        return res

    @staticmethod
    def _literales(hoja):  # (átomos positivos, átomos negados) en la rama de la hoja
        pos, neg, n = set(), set(), hoja
        while n:
            f = n.formula
            if f[0] == VAR:
                pos.add(f[1])
            elif f[0] == NOT and f[1][0] == VAR:
                neg.add(f[1][1])
            n = n.padre
        return pos, neg

    def _revisar_cierre(self, hoja: Nodo):
        pos, neg = self._literales(hoja)
        if pos & neg:
            hoja.cerrado, hoja.choque = True, min(pos & neg)

    def siguiente_nodo(self) -> Optional[Nodo]:
        """Próxima fórmula a expandir (en rama abierta, sin aplicar, no literal); prefiere α."""
        vivos = set()
        for h in self.hojas():
            n = None if h.cerrado else h
            while n and n.id not in vivos:
                vivos.add(n.id)
                n = n.padre
        cand = [n for n in self.nodos if n.id in vivos and not n.aplicado and not es_literal(n.formula)]
        return next((n for n in cand if regla_de_expansion(n.formula)[1] == "α"), cand[0] if cand else None)

    def paso(self) -> bool:
        """Aplica UNA regla de expansión. False si el tableau ya terminó."""
        n = None if self.terminado else self.siguiente_nodo()
        if n is None:
            self.terminado = True
            return False
        nombre, tipo, alts = regla_de_expansion(n.formula)
        abiertas = [h for h in self.hojas(n) if not h.cerrado]
        nuevas = []
        for h in abiertas:                       # se aplica en TODAS las ramas abiertas bajo n
            for alt in alts:
                act = h
                for f in alt:
                    act = self._nuevo(act, f, f"obtenido de [{n.id}] con la regla {nombre}")
                nuevas.append(act)
        n.aplicado = True
        for h in nuevas:
            self._revisar_cierre(h)
        cerradas = sum(h.cerrado for h in nuevas)
        self._pasos += 1
        detalle = " | ".join(", ".join(map(a_texto, alt)) for alt in alts)
        self.bitacora.append(
            f"Paso {self._pasos}: regla {nombre} ({tipo}) sobre [{n.id}] {a_texto(n.formula)} → "
            f"{'agrega' if tipo == 'α' else 'bifurca en'} {detalle}  (en {len(abiertas)} rama(s) abierta(s))"
            + (f"; se cierran {cerradas} ✕" if cerradas else ""))
        if len(self.nodos) > self.MAX_NODOS:
            raise TableauDemasiadoGrande(f"El tableau superó {self.MAX_NODOS} nodos.")
        if self.siguiente_nodo() is None:
            self.terminado = True
            self.bitacora.append("Fin: las ramas abiertas solo contienen literales.")
        return True

    def completar(self):
        while self.paso():
            pass

    def ramas(self, atomos: List[str]) -> List[Rama]:
        res = []
        for k, h in enumerate(self.hojas(), 1):
            if h.cerrado:
                res.append(Rama(k, True, h.choque, {}, [], False))
                continue
            pos, neg = self._literales(h)
            asign = {**dict.fromkeys(pos, True), **dict.fromkeys(neg, False)}
            modelo = {a: asign.get(a, False) for a in atomos}
            res.append(Rama(k, False, None, asign, [a for a in atomos if a not in asign],
                            all(evaluar(f, modelo) for f in self.formulas)))
        return res

    satisfacible = lambda self: any(not h.cerrado for h in self.hojas())

def calcular_layout(raiz: Nodo, medir, sep: float):
    """({id: (x_centro, profundidad)}, ancho_total, prof_max). Iterativo, sin Tk."""
    ancho, pila = {}, [(raiz, False)]
    while pila:
        n, visto = pila.pop()
        if visto:
            ancho[n.id] = max(medir(n), sum(ancho[h.id] for h in n.hijos) + sep * max(0, len(n.hijos) - 1))
        else:
            pila += [(n, True)] + [(h, False) for h in n.hijos]
    pos, prof_max, pila = {}, 0, [(raiz, 0.0, 0)]
    while pila:
        n, x0, d = pila.pop()
        pos[n.id], prof_max = (x0 + ancho[n.id] / 2, d), max(prof_max, d)
        x = x0 + (ancho[n.id] - sum(ancho[h.id] for h in n.hijos) - sep * (len(n.hijos) - 1)) / 2
        for h in n.hijos:
            pila.append((h, x, d + 1))
            x += ancho[h.id] + sep
    return pos, ancho[raiz.id], prof_max


# ============================ 4. INFORME ======================================
def construir_informe(tab: Tableau, items: List[Regla], reg: RegistroAtomos):
    """Lista de (texto, etiqueta) para pantalla o consola."""
    out, w = [], lambda txt, tag="": out.append((txt, tag))
    ramas = tab.ramas(reg.orden)
    abiertas = [r for r in ramas if not r.cerrada]
    w("CONCLUSIÓN\n", "titulo")
    if not tab.terminado:
        w("El tableau aún está en construcción: quedan fórmulas por expandir. "
          "Pulsa «Paso a paso» o «Resolver» para continuar.\n\n", "aviso")
    elif not abiertas:
        w("BASE DE CONOCIMIENTO INSATISFACIBLE\n", "mal")
        w("Todas las ramas se cierran (✕): las reglas y hechos no pueden ser verdaderos "
          "al mismo tiempo (son contradictorios).\n\n")
    else:
        w("BASE DE CONOCIMIENTO SATISFACIBLE\n", "ok")
        w(f"Queda al menos una rama abierta (○): existe(n) asignación(es) de verdad que hacen "
          f"verdaderas las {len(items)} reglas/hechos a la vez.\n\n")
    w(f"Ramas: {len(ramas)} en total — {len(abiertas)} abierta(s), {len(ramas) - len(abiertas)} cerrada(s)\n\n", "sub")
    V = lambda b: "V" if b else "F"
    for r in ramas:
        if r.cerrada:
            w(f"Rama {r.numero}: CERRADA ✕", "mal")
            w(f"   contiene {r.choque} y ¬{r.choque}\n")
            continue
        w(f"Rama {r.numero}: ABIERTA ○{'' if tab.terminado else ' (provisional)'}", "ok")
        asig = [f"{a} = {V(r.asignacion[a])}" for a in reg.orden if a in r.asignacion]
        w("   " + ",  ".join(asig + [f"{a} = V o F (indiferente)" for a in r.libres]) + "\n", "mono")
        if tab.terminado:
            w("      ✓ comprobado: esta asignación hace verdaderas todas las reglas y hechos\n" if r.verificada
              else "      ⚠ la comprobación falló (revisar)\n", "gris")
    w("\nREGLAS Y FÓRMULAS\n", "titulo")
    for it in items:
        w(f"{it.numero}. {it.texto}   ⇒   {a_texto(it.formula)}\n", "mono")
    w("\nÁTOMOS\n", "titulo")
    for a in reg.orden:
        w(f"{a} : {reg.significado(a)}\n", "mono")
    w("\nBITÁCORA DE EXPANSIÓN\n", "titulo")
    for linea in tab.bitacora:
        w(linea + "\n", "mono")
    return out

def informe_plano(texto_reglas: str, sinonimos: str = "") -> str:
    items, reg = analizar_base(texto_reglas, sinonimos)
    tab = Tableau([it.formula for it in items])
    tab.completar()
    return "".join(t for t, _ in construir_informe(tab, items, reg))


# ================== 5. HISTORIAL DE CASOS (JSON, sin Tk) ======================
def cargar_historial(ruta: Path = HISTORIAL) -> Dict[str, dict]:
    try:
        datos = json.loads(Path(ruta).read_text(encoding="utf-8"))
        return datos if isinstance(datos, dict) else {}
    except (OSError, ValueError):
        return {}

def guardar_caso(nombre: str, reglas: str, sinonimos: str = "", ruta: Path = HISTORIAL):
    """Crea el caso o lo sobrescribe (así se guardan las modificaciones)."""
    h, ahora = cargar_historial(ruta), datetime.now().isoformat(timespec="seconds")
    h[nombre] = {"reglas": reglas.strip(), "sinonimos": sinonimos.strip(),
                 "creado": h.get(nombre, {}).get("creado", ahora), "modificado": ahora}
    Path(ruta).write_text(json.dumps(h, ensure_ascii=False, indent=2), encoding="utf-8")

def eliminar_caso(nombre: str, ruta: Path = HISTORIAL) -> bool:
    h = cargar_historial(ruta)
    ok = h.pop(nombre, None) is not None
    if ok:
        Path(ruta).write_text(json.dumps(h, ensure_ascii=False, indent=2), encoding="utf-8")
    return ok

def editar_reglas(texto: str, agregar: str = "", quitar: tuple = ()) -> str:
    """Quita líneas (numeradas desde 1 entre las no vacías) y/o agrega una al final."""
    ls = [l for l in texto.splitlines() if l.strip()]
    return "\n".join([l for i, l in enumerate(ls, 1) if i not in quitar] + ([agregar.strip()] if agregar.strip() else []))


# ======================= 6. EJEMPLOS Y PRUEBAS ================================
EJEMPLOS = [  # (nombre, reglas, sinónimos, ¿satisfacible?)
    ("1. Satisfacible: cadena de consecuencias",
     "Si llueve entonces el suelo está mojado\nSi el suelo está mojado entonces hay riesgo de resbalar\nLlueve", "", True),
    ("2. Insatisfacible: modus tollens", "Si llueve entonces hay nubes\nLlueve\nNo hay nubes", "", False),
    ("3. Varias ramas abiertas («si» invertido y «solo si»)",
     "Hace sol o llueve\nVoy al parque si hace sol\nMe quedo en casa solo si llueve", "", True),
    ("4. Bicondicional", "Apruebo si y solo si estudio\nNo estudio\nApruebo o trabajo", "", True),
    ("5. Negación de una conjunción",
     "No es cierto que llueve y hace frío\nHace frío\nSi no llueve entonces salgo a correr", "", True),
    ("6. «Ni… ni…» y «no» dentro de la frase",
     "Ni llueve ni nieva\nSi no nieva entonces hace frío\nCarla no va a la fiesta\n"
     "Si hace frío entonces Carla va a la fiesta", "", False),
    ("7. Acertijo insatisfacible (fiesta)",
     "Si Ana va a la fiesta entonces Beto va a la fiesta\n"
     "Si Beto va a la fiesta entonces Carla no va a la fiesta\nAna va a la fiesta y Carla va a la fiesta", "", False),
    ("8. Sinónimos", "Si hace sol entonces voy a la playa\nEstá soleado\nNo voy a la playa", "está soleado = hace sol", False),
    ("9. Notación simbólica", "p -> q\nq -> r\np\n¬r", "", False),
    ("10. Equivalencias y enumeraciones", "Llueve, nieva o graniza\nLlueve si y solo si nieva\nNo graniza", "", True),
]

def _modelos_tabla(fs, atomos):  # modelos por tabla de verdad
    return {v for v in itertools.product([False, True], repeat=len(atomos))
            if all(evaluar(f, dict(zip(atomos, v))) for f in fs)}

def _modelos_ramas(tab: Tableau, atomos):  # modelos que describen las ramas abiertas
    return {m for r in tab.ramas(atomos) if not r.cerrada for m in itertools.product(
        *[[r.asignacion[a]] if a in r.asignacion else [False, True] for a in atomos])}

def _aleatoria(rng, atomos, prof):
    if prof == 0 or rng.random() < 0.2:
        a = (VAR, rng.choice(atomos))
        return Not(a) if rng.random() < 0.3 else a
    op, sub = rng.choice([NOT, AND, OR, IMP, IFF]), lambda: _aleatoria(rng, atomos, prof - 1)
    return Not(sub()) if op == NOT else (op, sub(), sub())


CASOS = [l.split("|") for l in """Si llueve entonces hay nubes|p → q
Llueve y no hace frío|p ∧ ¬q
Voy al parque si hace sol|q → p
Me quedo en casa solo si llueve|p → q
Ni llueve ni nieva|¬p ∧ ¬q
No llueve ni nieva|¬p ∧ ¬q
No es cierto que llueve o nieva|¬(p ∨ q)
Llueve si y solo si nieva|p ↔ q
Si llueve y hace frío entonces nieva o graniza|(p ∧ q) → (r ∨ s)
Si llueve, nieva|p → q
Cuando llueve, hay nubes|p → q
Carla no va a la fiesta|¬p
Llueve, nieva y hace frío|p ∧ q ∧ r
Llueve, nieva o hace frío|p ∨ q ∨ r
Si llueve entonces si hace frío entonces nieva|p → (q → r)
Salgo a correr a menos que llueva|¬q → p
(llueve o nieva) y hace frío|(p ∨ q) ∧ r""".splitlines()]

def ejecutar_pruebas() -> int:
    fallos = 0

    def ok(cond, desc):
        nonlocal fallos
        print(("  ✓ " if cond else "  ✗ ") + desc)
        fallos += not cond

    print("1) Lenguaje natural")
    for txt, esp in CASOS:
        try:
            obt = a_texto(analizar_base(txt)[0][0].formula)
        except ErrorBase as e:
            obt = f"ERROR {e}"
        ok(obt == esp, f"«{txt}» → {obt}")
    ok(analizar_base("Llueve\nSi LLUEVE entonces hay nubes\nNo llueve")[1].orden == ["p", "q"], "misma proposición → misma letra")

    print("\n2) Ejemplos de la aplicación")
    for nombre, reglas, sin, esp in EJEMPLOS:
        items, reg = analizar_base(reglas, sin)
        fs = [i.formula for i in items]
        tab = Tableau(fs)
        tab.completar()
        ok(tab.satisfacible() == esp and all(r.verificada for r in tab.ramas(reg.orden) if not r.cerrada)
           and _modelos_ramas(tab, reg.orden) == _modelos_tabla(fs, reg.orden), nombre)

    print("\n3) Pruebas aleatorias")
    rng, malos = random.Random(7), 0
    for _ in range(400):                                    # fórmula → texto → análisis
        f = _aleatoria(rng, list("pqrs"), 4)
        g = analizar_base(a_texto(f))[0][0].formula
        at = sorted(atomos_de(f) | atomos_de(g))
        malos += _modelos_tabla([f], at) != _modelos_tabla([g], at)
    ok(malos == 0, f"400 fórmulas reinterpretadas correctamente ({malos} fallos)")
    malos, limite, Tableau.MAX_NODOS = 0, Tableau.MAX_NODOS, 100000
    for _ in range(600):                                    # tableau vs. tabla de verdad
        fs = [_aleatoria(rng, list("pqrs"), 3) for _ in range(rng.randint(1, 3))]
        at = sorted(set().union(*map(atomos_de, fs)))
        tab = Tableau(fs)
        tab.completar()
        malos += not (tab.satisfacible() == bool(_modelos_tabla(fs, at)) and _modelos_ramas(tab, at) == _modelos_tabla(fs, at))
    Tableau.MAX_NODOS = limite
    ok(malos == 0, f"600 casos: veredicto y modelos coinciden ({malos} discrepancias)")

    print("\n4) Distribución del árbol e historial")
    tab = Tableau([i.formula for i in analizar_base(EJEMPLOS[2][1])[0]])
    tab.completar()
    pos, ancho, _ = calcular_layout(tab.raiz, lambda n: 60, 10)
    ok(len(pos) == len(tab.nodos) and ancho > 0, f"{len(pos)} nodos ubicados")
    ruta = Path(tempfile.mkdtemp()) / "h.json"
    guardar_caso("caso", "Llueve\nSi llueve entonces hay nubes", "", ruta)
    guardar_caso("caso", editar_reglas(cargar_historial(ruta)["caso"]["reglas"], agregar="No hay nubes"), "", ruta)
    r3 = cargar_historial(ruta)["caso"]["reglas"]
    ok(r3.count("\n") == 2, "agregar una proposición y sobrescribir el caso")
    guardar_caso("caso", editar_reglas(r3, quitar=(3,)), "", ruta)
    ok(len(analizar_base(cargar_historial(ruta)["caso"]["reglas"])[0]) == 2, "quitar una proposición y reanalizar")
    ok(eliminar_caso("caso", ruta) and not cargar_historial(ruta), "eliminar el caso")
    print("\n" + ("TODAS LAS PRUEBAS PASARON ✓" if fallos == 0 else f"HAY {fallos} PRUEBA(S) FALLIDA(S) ✗"))
    return 1 if fallos else 0


# ======================= 7. INTERFAZ GRÁFICA ==================================
class Aplicacion(tk.Tk if tk else object):
    TAGS = {"titulo": dict(font=("TkDefaultFont", 15, "bold"), spacing3=6),
            "sub": dict(font=("TkDefaultFont", 12, "bold"), spacing1=8, spacing3=3),
            "ok": dict(foreground="#15803d", font=("TkDefaultFont", 12, "bold")),
            "mal": dict(foreground="#b91c1c", font=("TkDefaultFont", 12, "bold")),
            "aviso": dict(foreground="#b45309"), "gris": dict(foreground="#4b5563"), "mono": dict(font=("TkFixedFont", 11))}

    def __init__(self):
        super().__init__()
        self.title("Tableaux semánticos · Lógica proposicional")
        self.geometry("1320x840")
        self.tab, self.zoom, self.caso, self._firma = None, 1.0, None, None
        self._f = tkfont.nametofont("TkDefaultFont").copy()
        self.estado = tk.StringVar()
        ttk.Label(self, textvariable=self.estado, relief="sunken", padding=(8, 2)).pack(side="bottom", fill="x")
        izq = ttk.Frame(self, padding=8)
        izq.pack(side="left", fill="y")
        etiqueta = lambda t: ttk.Label(izq, text=t, font=("TkDefaultFont", 10, "bold")).pack(anchor="w")
        etiqueta("Reglas y hechos (uno por línea)")
        self.txt_reglas = tk.Text(izq, width=42, height=10, wrap="word", undo=True)
        self.txt_reglas.pack(fill="both", expand=True, pady=3)
        fila = ttk.Frame(izq)                                    # agregar / quitar proposiciones
        fila.pack(fill="x", pady=(0, 6))
        self.ent = ttk.Entry(fila)
        self.ent.pack(side="left", fill="x", expand=True)
        self.ent.bind("<Return>", lambda e: self.agregar())
        ttk.Button(fila, text="＋ Agregar", command=self.agregar).pack(side="left", padx=3)
        ttk.Button(fila, text="− Quitar línea", command=self.quitar).pack(side="left")
        etiqueta("Sinónimos (opcional): «frase = frase»")
        self.txt_sin = tk.Text(izq, width=42, height=3, wrap="word")
        self.txt_sin.pack(fill="x", pady=(2, 6))
        etiqueta("Ejemplos")
        cmb = ttk.Combobox(izq, state="readonly", values=[e[0] for e in EJEMPLOS])
        cmb.pack(fill="x", pady=(2, 6))
        cmb.bind("<<ComboboxSelected>>", lambda e: self._cargar(*EJEMPLOS[cmb.current()][1:3]))
        etiqueta("Historial de casos (doble clic abre)")
        self.lst = tk.Listbox(izq, height=6, exportselection=False)
        self.lst.pack(fill="both", expand=True, pady=(2, 4))
        self.lst.bind("<Double-Button-1>", lambda e: self.abrir())
        bots = ttk.Frame(izq)
        bots.pack(fill="x")
        for i, (txt, cmd) in enumerate([
                ("Resolver", lambda: self._avanzar(True)), ("Paso a paso", lambda: self._avanzar(False)),
                ("Reiniciar", self.reiniciar), ("Limpiar", lambda: self._cargar("", "")),
                ("Guardar caso", self.guardar), ("Guardar como…", lambda: self.guardar(True)),
                ("Abrir caso", self.abrir), ("Eliminar caso", self.eliminar),
                ("Zoom +", lambda: self._zoom(1.18)), ("Zoom −", lambda: self._zoom(0.85))]):
            ttk.Button(bots, text=txt, command=cmd).grid(row=i // 2, column=i % 2, sticky="ew", padx=2, pady=2)
        bots.columnconfigure((0, 1), weight=1)

        self.nb = nb = ttk.Notebook(self)
        nb.pack(side="left", fill="both", expand=True, padx=(0, 8), pady=8)
        marco = ttk.Frame(nb)
        c = self.canvas = tk.Canvas(marco, background="white")
        for orient, side, cmd in (("vertical", "right", c.yview), ("horizontal", "bottom", c.xview)):
            sb = ttk.Scrollbar(marco, orient=orient, command=cmd)
            sb.pack(side=side, fill="y" if side == "right" else "x")
            c.configure(**{"yscrollcommand" if side == "right" else "xscrollcommand": sb.set})
        c.pack(fill="both", expand=True)
        c.bind("<ButtonPress-1>", lambda e: c.scan_mark(e.x, e.y))
        c.bind("<B1-Motion>", lambda e: c.scan_dragto(e.x, e.y, gain=1))
        for ev, d in (("<Button-4>", -1), ("<Button-5>", 1)):
            c.bind(ev, lambda e, d=d: c.yview_scroll(d, "units"))
        c.bind("<MouseWheel>", lambda e: c.yview_scroll(-1 if e.delta > 0 else 1, "units"))
        self.txt_res = tk.Text(nb, wrap="word", padx=12, pady=10, state="disabled")
        for tag, cfg in self.TAGS.items():
            self.txt_res.tag_configure(tag, **cfg)
        nb.add(marco, text="Tableau")
        nb.add(self.txt_res, text="Resultado")
        self._hist()
        self._cargar(*EJEMPLOS[0][1:3])

    def _cargar(self, reglas, sin, caso=None):
        for t, texto in ((self.txt_reglas, reglas), (self.txt_sin, sin)):
            t.delete("1.0", "end")
            t.insert("1.0", texto)
        self.tab, self._firma, self.caso = None, None, caso
        self._pintar()

    def _analizar(self) -> bool:
        reglas, sin = self.txt_reglas.get("1.0", "end"), self.txt_sin.get("1.0", "end")
        try:
            self.items, self.reg = analizar_base(reglas, sin)
        except ErrorBase as e:
            messagebox.showerror("No pude interpretar el texto", "\n\n".join(e.errores))
            return False
        self._firma, self.tab = (reglas, sin), Tableau([it.formula for it in self.items])
        return True

    def _avanzar(self, completo: bool):
        actual = (self.txt_reglas.get("1.0", "end"), self.txt_sin.get("1.0", "end"))
        if completo or self.tab is None or self._firma != actual:
            if not self._analizar():
                return
        try:
            if completo:
                self.tab.completar()
            elif not self.tab.paso():
                self.estado.set("El tableau ya terminó. Pulsa «Reiniciar» para empezar de nuevo.")
        except TableauDemasiadoGrande as e:
            messagebox.showwarning("Tableau demasiado grande", f"{e}\nSe muestra lo construido hasta ahora.")
        self._pintar()
        self.nb.select(0)

    def reiniciar(self):
        if self._analizar():
            self._pintar()

    # ---- edición de proposiciones e historial -----------------------------------
    def agregar(self):
        if self.ent.get().strip():
            self._cargar(editar_reglas(self.txt_reglas.get("1.0", "end"), self.ent.get()),
                         self.txt_sin.get("1.0", "end").strip(), self.caso)
            self.ent.delete(0, "end")

    def quitar(self):
        self.txt_reglas.delete("insert linestart", "insert lineend+1c")
        self.tab = None

    def _hist(self, sel=None):
        h = cargar_historial()
        self.lst.delete(0, "end")
        for n in sorted(h, key=lambda k: h[k].get("modificado", ""), reverse=True):
            self.lst.insert("end", n)
            if n == sel:
                self.lst.selection_set("end")

    def _seleccionado(self):
        s = self.lst.curselection()
        return self.lst.get(s[0]) if s else None

    def guardar(self, como=False):
        nombre = self.caso
        if como or not nombre:
            nombre = (simpledialog.askstring("Guardar caso", "Nombre del caso:", initialvalue=nombre or "", parent=self) or "").strip()
            if not nombre or (nombre in cargar_historial() and nombre != self.caso and not messagebox.askyesno(
                    "Sobrescribir", f"Ya existe «{nombre}». ¿Sobrescribirlo?")):
                return
        guardar_caso(nombre, self.txt_reglas.get("1.0", "end"), self.txt_sin.get("1.0", "end"))
        self.caso = nombre
        self._hist(nombre)
        self.estado.set(f"Caso «{nombre}» guardado en {HISTORIAL.name}.")

    def abrir(self):
        nombre = self._seleccionado()
        c = cargar_historial().get(nombre) if nombre else None
        if c:
            self._cargar(c["reglas"], c.get("sinonimos", ""), nombre)
            self.estado.set(f"Caso «{nombre}» abierto. Modifícalo y pulsa «Guardar caso» para actualizarlo.")

    def eliminar(self):
        nombre = self._seleccionado()
        if nombre and messagebox.askyesno("Eliminar", f"¿Eliminar el caso «{nombre}» del historial?"):
            eliminar_caso(nombre)
            self.caso = None if nombre == self.caso else self.caso
            self._hist()

    # ---- vistas -----------------------------------------------------------------
    def _zoom(self, factor):
        self.zoom = max(0.45, min(2.2, self.zoom * factor))
        self._pintar()

    def _pintar(self):
        """Redibuja el árbol, el informe y la línea de estado."""
        t, c, z = self.tab, self.canvas, self.zoom
        c.delete("all")
        self.txt_res.configure(state="normal")
        self.txt_res.delete("1.0", "end")
        if t is None:
            self.txt_res.configure(state="disabled")
            self.estado.set("Escribe tus reglas y pulsa «Resolver» o «Paso a paso».")
            return
        for txt, tag in construir_informe(t, self.items, self.reg):
            self.txt_res.insert("end", txt, tag)
        self.txt_res.configure(state="disabled")
        ab, tot = sum(not h.cerrado for h in t.hojas()), len(t.hojas())
        self.estado.set(f"Tableau en construcción… ({len(t.nodos)} nodos). Sigue con «Paso a paso»." if not t.terminado else
                        f"SATISFACIBLE — {ab} rama(s) abierta(s) ○, {tot - ab} cerrada(s) ✕" if ab else
                        f"INSATISFACIBLE — las {tot} rama(s) se cierran ✕")
        self._f.configure(size=max(7, int(11 * z)))
        pad, alto, fila, sep, mg = (int(k * z) for k in (10, 28, 50, 20, 30))
        et = lambda n: f"{n.id}. {a_texto(n.formula)}" + ("  ✓" if n.aplicado else "")
        medir = lambda n: self._f.measure(et(n)) + 2 * pad
        pos, ancho, prof = calcular_layout(t.raiz, medir, sep)
        self.update_idletasks()
        dx = max(0, (c.winfo_width() - ancho - 2 * mg) / 2)      # centra árboles pequeños
        xy = lambda n: (dx + mg + pos[n.id][0], mg + pos[n.id][1] * fila)
        num = {h.id: k for k, h in enumerate(t.hojas(), 1)}
        for n in t.nodos:
            for h in n.hijos:
                c.create_line(xy(n)[0], xy(n)[1] + alto, *xy(h), fill="#9ca3af")
        for n in t.nodos:
            x, y = xy(n)
            w, tag = medir(n) / 2, f"n{n.id}"
            fondo = "#e5e7eb" if n.aplicado else "#ffffff" if es_literal(n.formula) else "#fef3c7"   # gris=aplicada
            borde, gr = ("#2563eb", 3) if n.premisa else ("#6b7280", 1)
            if not n.hijos and (n.cerrado or t.terminado):                                           # hoja final
                borde, fondo, gr = ("#dc2626", "#fee2e2", 2) if n.cerrado else ("#16a34a", "#dcfce7", 2)
                c.create_text(x, y + alto + int(14 * z), text=("✕" if n.cerrado else "○") + f"  Rama {num[n.id]}", fill=borde, font=self._f)
            c.create_rectangle(x - w, y, x + w, y + alto, fill=fondo, outline=borde, width=gr, tags=tag)
            c.create_text(x, y + alto / 2, text=et(n), font=self._f, tags=tag)
            c.tag_bind(tag, "<Enter>", lambda e, n=n: self.estado.set(
                f"[{n.id}] {a_texto(n.formula)} · {n.origen}" + (" · aplicada ✓" if n.aplicado else "")
                + (f" · RAMA CERRADA: {n.choque} y ¬{n.choque}" if n.cerrado else "")))
        c.configure(scrollregion=(0, 0, max(ancho + 2 * mg + 2 * dx, c.winfo_width()), 2 * mg + (prof + 1) * fila + int(30 * z)))


# ================================ MAIN ========================================
def main():
    a = sys.argv[1:]
    if "--pruebas" in a:
        sys.exit(ejecutar_pruebas())
    if "--demo" in a:
        for nombre, reglas, sin, _ in EJEMPLOS:
            print("=" * 78 + f"\n{nombre}\n" + "=" * 78 + "\n" + informe_plano(reglas, sin) + "\n")
    elif tk is None:
        sys.exit("No se encontró tkinter (p. ej. «sudo apt install python3-tk»). Usa --demo para ver resultados en consola.")
    else:
        Aplicacion().mainloop()


if __name__ == "__main__":
    main()
