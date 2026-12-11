#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""3er parcial · Parte A (1 y 2): encadenamiento hacia ADELANTE y hacia ATRÁS.

Reutiliza el analizador de lenguaje natural de ../tableaux.py (2do parcial).
Idea: cada regla/hecho (fórmula) se pasa a CLÁUSULAS (forma normal conjuntiva).
Una cláusula es una disyunción de literales; «Si p entonces q» es la cláusula (¬p ∨ q).
Así una sola regla sirve en los dos sentidos (p=V ⇒ q=V   y   q=F ⇒ p=F) y
los hechos son cláusulas de un solo literal.

  · Adelante: se dispara toda cláusula en la que todos los literales menos uno ya son
    falsos; el que queda se vuelve verdadero. Se repite hasta que no haya más disparos.
  · Atrás: para probar un literal se busca una cláusula que lo contenga y se piden como
    submetas las negaciones de los demás literales (recursivo, con detección de ciclos).
  · Verificación: el tableau del 2do parcial confirma si la meta es consecuencia lógica.
"""
from __future__ import annotations
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Tuple

_AQUI = Path(__file__).resolve().parent
for _p in (_AQUI.parent, _AQUI):          # tableaux.py puede estar en la carpeta padre o en esta
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))
from Parcial_3.Arbol_Semantico import (VAR, NOT, AND, OR, IMP, IFF, Not, And, Analizador, ErrorBase, ErrorSintaxis,  # noqa: E402
                      Regla, Tableau, TableauDemasiadoGrande, quitar_acentos, tokenizar)

Literal = Tuple[str, bool]                 # ("p", True) = p ; ("p", False) = ¬p
V = lambda b: "V" if b else "F"


# ===================== 1. FÓRMULAS → CLÁUSULAS ================================
def nnf(f, pos: bool = True):
    """Forma normal negada: sin →, ↔ y con ¬ solo delante de átomos."""
    op = f[0]
    if op == VAR:
        return f if pos else (NOT, f)
    if op == NOT:
        return nnf(f[1], not pos)
    a, b = f[1], f[2]
    if op == IMP:
        return nnf((OR, (NOT, a), b), pos)
    if op == IFF:
        return nnf((AND, (IMP, a, b), (IMP, b, a)), pos)
    if pos:
        return (op, nnf(a, True), nnf(b, True))
    return (OR if op == AND else AND, nnf(a, False), nnf(b, False))      # De Morgan

def _cnf(f) -> List[frozenset]:
    op = f[0]
    if op == VAR:
        return [frozenset({(f[1], True)})]
    if op == NOT:
        return [frozenset({(f[1][1], False)})]
    izq, der = _cnf(f[1]), _cnf(f[2])
    return izq + der if op == AND else [a | b for a in izq for b in der]  # ∨ se distribuye sobre ∧

def a_clausulas(f) -> List[frozenset]:
    """Fórmula → lista de cláusulas (sin tautologías ni repetidas)."""
    res = []
    for c in _cnf(nnf(f)):
        if any((a, not s) in c for a, s in c) or c in res:
            continue
        res.append(c)
    return res

@dataclass(frozen=True)
class Clausula:
    regla: int          # número de la regla/hecho de la que proviene
    lits: frozenset

def clausulas_de(items: List[Regla]) -> List[Clausula]:
    return [Clausula(it.numero, c) for it in items for c in a_clausulas(it.formula)]

def lit_txt(l: Literal, reg=None, sep: str = "=") -> str:
    """«q = V»; con el registro agrega el significado: «q = V  (Hay nubes)»."""
    t = f"{l[0]} {sep} {V(l[1])}"
    return t + (f"  ({reg.frases[l[0]][0]})" if reg is not None and l[0] in reg.frases else "")

def frase(reg, l: Literal) -> str:
    """Literal → frase hablada: «es cierto que hay nubes» / «no es cierto que hay nubes»."""
    base = reg.frases[l[0]][0] if l[0] in reg.frases else l[0]
    return ("es cierto que " if l[1] else "no es cierto que ") + base.lower()


# ===================== 2. ENCADENAMIENTO HACIA ADELANTE =======================
@dataclass
class Disparo:
    numero: int
    regla: int
    premisas: List[Literal]       # valores ya conocidos que lo justifican
    conclusion: Literal

@dataclass
class ResAdelante:
    valores: Dict[str, bool]
    disparos: List[Disparo]
    contradiccion: Optional[str]
    sin_disparar: List[int]

def encadenar_adelante(items: List[Regla]) -> ResAdelante:
    """Deduce todo lo que se pueda a partir de los hechos. Orden determinista:
    en cada vuelta se dispara la primera cláusula (en orden de reglas) que pueda dispararse."""
    cls, val, disp, contra = clausulas_de(items), {}, [], None
    textos = {it.numero: it.texto for it in items}
    while contra is None:
        for c in cls:
            if any(a in val and val[a] == s for a, s in c.lits):
                continue                                           # ya satisfecha
            libres = [l for l in sorted(c.lits) if l[0] not in val]
            if not libres:                                         # todos sus literales son falsos
                est = ", ".join(f"{a} = {V(val[a])}" for a, _ in sorted(c.lits))
                contra = f"R{c.regla} «{textos[c.regla]}» queda violada ({est})"
                break
            if len(libres) == 1:                                   # ¡se dispara!
                a, s = libres[0]
                prem = [(x, not y) for x, y in sorted(c.lits) if x in val]
                val[a] = s
                disp.append(Disparo(len(disp) + 1, c.regla, prem, (a, s)))
                break
        else:
            break                                                  # una vuelta completa sin disparos
    usadas = {d.regla for d in disp}
    return ResAdelante(val, disp, contra, [it.numero for it in items if it.numero not in usadas])

def texto_disparo(d: Disparo, textos: Dict[int, str]) -> str:
    c = lit_txt(d.conclusion)
    if not d.premisas:
        return f"{d.numero}. R{d.regla} «{textos[d.regla]}» es un hecho → {c}"
    pr = ", ".join(lit_txt(p, sep="es") for p in d.premisas)
    return f"{d.numero}. R{d.regla} «{textos[d.regla]}» se dispara porque {pr} → {c}"

def informe_adelante(items: List[Regla], reg) -> Tuple[str, str]:
    """(texto para pantalla, resumen para voz)."""
    res, textos = encadenar_adelante(items), {it.numero: it.texto for it in items}
    L = ["ENCADENAMIENTO HACIA ADELANTE",
         "Una regla «se dispara» cuando ya se conocen todas sus condiciones menos una: esa queda determinada.\n",
         "ORDEN DE DISPARO"]
    L += [texto_disparo(d, textos) for d in res.disparos] or ["(ninguna regla se pudo disparar)"]
    if res.contradiccion:
        L += ["", f"⚠ CONTRADICCIÓN: {res.contradiccion}.", "Las reglas y hechos no pueden ser verdaderos a la vez."]
    L += ["", "VALORES DEDUCIDOS"]
    L += [f"  {lit_txt((a, res.valores[a]), reg)}" for a in reg.orden if a in res.valores] or ["  (ninguno)"]
    libres = [a for a in reg.orden if a not in res.valores]
    if libres:
        L += ["", "SIN DETERMINAR (las reglas no los fijan por encadenamiento)"]
        L += [f"  {a}  ({reg.frases[a][0]})" for a in libres]
    if res.sin_disparar:
        L += ["", "Reglas que no aportaron nada: " + ", ".join(f"R{n}" for n in res.sin_disparar)]
    # --- resumen hablado
    if res.contradiccion:
        voz = "Encontré una contradicción: las reglas y los hechos no pueden ser verdaderos a la vez."
    elif not res.disparos:
        voz = "No pude deducir nada con las reglas y hechos actuales."
    else:
        voz = (f"Disparé {len(res.disparos)} reglas. Concluí que "
               + "; ".join(frase(reg, (a, res.valores[a])) for a in reg.orden if a in res.valores) + ".")
    return "\n".join(L), voz


# ===================== 3. ENCADENAMIENTO HACIA ATRÁS ==========================
@dataclass
class Prueba:
    meta: Literal
    ok: bool
    regla: Optional[int] = None
    subs: List["Prueba"] = field(default_factory=list)
    motivo: str = ""
    intentos: List[Tuple[int, List["Prueba"]]] = field(default_factory=list)   # reglas probadas que fallaron

def demostrar(meta: Literal, cls: List[Clausula], camino: tuple = (), memo: Optional[dict] = None) -> Prueba:
    """¿Se puede demostrar el literal `meta`? Devuelve el árbol de reglas/submetas."""
    memo = {} if memo is None else memo
    if meta in camino:
        return Prueba(meta, False, motivo="círculo vicioso: para probarla haría falta ella misma")
    if meta in memo:
        return memo[meta]
    candidatas = [c for c in cls if meta in c.lits]
    if not candidatas:
        return Prueba(meta, False, motivo="ninguna regla permite concluirla")
    intentos = []
    for c in candidatas:
        subs, ok = [], True
        for sg in [(a, not s) for a, s in sorted(c.lits) if (a, s) != meta]:     # submetas
            p = demostrar(sg, cls, camino + (meta,), memo)
            subs.append(p)
            if not p.ok:
                ok = False
                break
        if ok:
            memo[meta] = Prueba(meta, True, c.regla, subs)
            return memo[meta]
        intentos.append((c.regla, subs))
    return Prueba(meta, False, motivo="no se cumplen las condiciones de ninguna regla que la concluye", intentos=intentos)

def dibujar(p: Prueba, textos: Dict[int, str], reg, nivel: int = 0, out: Optional[list] = None) -> List[str]:
    out, s, m = [] if out is None else out, "    " * nivel, lit_txt(p.meta, reg)
    if p.ok and not p.subs:
        out.append(f"{s}✓ {m} — R{p.regla} es un hecho")
    elif p.ok:
        out.append(f"{s}✓ {m} — por R{p.regla} «{textos[p.regla]}», que exige:")
        for q in p.subs:
            dibujar(q, textos, reg, nivel + 1, out)
    elif p.intentos:
        out.append(f"{s}✗ {m} — {p.motivo}; lo intenté con:")
        for r, subs in p.intentos:
            out.append(f"{s}    · R{r} «{textos[r]}» (falló):")
            for q in subs:
                dibujar(q, textos, reg, nivel + 2, out)
    else:
        out.append(f"{s}✗ {m} — {p.motivo}")
    return out

def reglas_usadas(p: Prueba, acc: Optional[list] = None) -> List[int]:
    """Reglas de una prueba, en orden de uso (de los hechos hacia la meta)."""
    acc = [] if acc is None else acc
    for q in p.subs:
        reglas_usadas(q, acc)
    if p.ok and p.regla not in acc:
        acc.append(p.regla)
    return acc

def _lit_formula(l: Literal):
    return (VAR, l[0]) if l[1] else Not((VAR, l[0]))

def analisis_semantico(items: List[Regla], metas: List[Literal]) -> Optional[Tuple[bool, bool]]:
    """Con el tableau del 2do parcial: (reglas consistentes, la meta es consecuencia lógica)."""
    fs = [it.formula for it in items]
    meta = _lit_formula(metas[0])
    for m in metas[1:]:
        meta = And(meta, _lit_formula(m))
    try:
        base, neg = Tableau(fs), Tableau(fs + [Not(meta)])
        base.completar()
        neg.completar()
    except TableauDemasiadoGrande:
        return None
    return base.satisfacible(), not neg.satisfacible()

def _literales_meta(f) -> List[Literal]:
    if f[0] == AND:
        return _literales_meta(f[1]) + _literales_meta(f[2])
    if f[0] == VAR:
        return [(f[1], True)]
    if f[0] == NOT and f[1][0] == VAR:
        return [(f[1][1], False)]
    if f[0] == NOT and f[1][0] == NOT:
        return _literales_meta(f[1][1])
    raise ErrorSintaxis("la meta debe ser una proposición simple (o varias unidas con «y»)")

_PREF_META = sorted((tuple(p.split()) for p in (
    "se puede demostrar que", "se puede concluir que", "se puede demostrar", "se puede concluir",
    "puedes demostrar que", "puedo demostrar que", "puedo concluir que", "es posible demostrar que",
    "es posible concluir que", "demuestra que", "demuestrame que", "demostrar que", "pregunta", "meta")),
    key=lambda p: -len(p))

def analizar_meta(texto: str, reg) -> List[Literal]:
    """«¿Voy a trabajar?» → [("p", True)]. Acepta «no …» y conjunciones con «y»."""
    toks = tokenizar(texto)
    ks = [quitar_acentos(t) for t in toks]
    for pref in _PREF_META:
        if tuple(ks[:len(pref)]) == pref:
            toks = toks[len(pref):]
            break
    if not toks:
        raise ErrorSintaxis("la meta está vacía")
    return _literales_meta(Analizador(reg).analizar(" ".join(toks)))

def informe_atras(items: List[Regla], reg, metas: List[Literal]) -> Tuple[str, str]:
    """(texto para pantalla, resumen para voz)."""
    cls, textos = clausulas_de(items), {it.numero: it.texto for it in items}
    pruebas = [demostrar(m, cls) for m in metas]
    contr = []
    if all(p.ok for p in pruebas):
        ver = "si"
    else:
        contr = [demostrar((a, not s), cls) for a, s in metas]
        ver = "no" if any(p.ok for p in contr) else "indeterminado"
    sem = analisis_semantico(items, metas)
    en_reglas = {a for c in cls for a, _ in c.lits}
    meta_txt = " y ".join(lit_txt(m, reg) for m in metas)

    L = ["ENCADENAMIENTO HACIA ATRÁS", f"Meta: {meta_txt}"]
    for m in metas:
        if m[0] not in en_reglas:
            L.append(f"Aviso: «{reg.frases[m[0]][0]}» no aparece en ninguna regla ni hecho.")
    L.append("")
    if ver == "si":
        L.append("RESPUESTA: SÍ, se puede demostrar.")
    elif ver == "no":
        L.append("RESPUESTA: NO se puede demostrar; en cambio se demuestra lo contrario.")
    else:
        L.append("RESPUESTA: NO se puede demostrar (ni refutar) con encadenamiento hacia atrás.")
    L += ["", "CADENA DE JUSTIFICACIÓN (meta → submetas → hechos)"]
    for p in (pruebas if ver != "no" else [q for q in contr if q.ok][:1]):
        L += dibujar(p, textos, reg)
    usadas = []
    for p in (pruebas if ver == "si" else [q for q in contr if q.ok][:1] if ver == "no" else []):
        usadas += [r for r in reglas_usadas(p) if r not in usadas]
    if usadas:
        L += ["", "Orden de uso (de los hechos hacia la meta): " + " → ".join(f"R{r}" for r in usadas)]
    if sem is not None:
        consistente, cons = sem
        L.append("")
        if not consistente:
            L.append("Verificación con tableau: las reglas son contradictorias, así que de ellas se sigue cualquier meta.")
        elif cons and ver != "si":
            L.append("Verificación con tableau: la meta SÍ es consecuencia lógica, pero exige razonar por casos "
                     "(reglas con «o» u otras no dirigidas), que el encadenamiento no cubre.")
        else:
            L.append("Verificación con tableau (reglas + negación de la meta): "
                     + ("todas las ramas se cierran ✕ → la meta se sigue lógicamente." if cons else
                        "queda una rama abierta ○ → la meta NO se sigue lógicamente."))
    # --- resumen hablado
    meta_v = " y ".join(frase(reg, m) for m in metas)
    if ver == "si":
        voz = (f"Sí, se puede demostrar que {meta_v}. Lo justifican, en orden: "
               + "; ".join(f"regla {r}, {textos[r]}" for r in usadas) + ".")
    elif ver == "no":
        voz = f"No se puede demostrar que {meta_v}; lo que se demuestra es lo contrario."
    elif sem and sem[0] and sem[1]:
        voz = f"El encadenamiento no puede demostrar que {meta_v}, aunque sí se sigue lógicamente por casos."
    else:
        voz = f"No se puede demostrar que {meta_v} con las reglas actuales."
    return "\n".join(L), voz
