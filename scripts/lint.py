#!/usr/bin/env python3
"""Source checks for ProbLib. Reads text only; does not run Lean.

Usage: python3 scripts/lint.py [file.lean ...]   (default: every module)

Checks the file header, the module skeleton, forbidden commands, that every public declaration has a
blueprint tag, the labels in the tags, code line and file length, that imports respect the
`LAYERS` below, and that every module is placed in `blueprint/src/content.tex`. A folder has a
guide: a module of the same name that imports exactly the files and folders in it. `ProbLib.lean`
imports the guides of the top folders.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIB = ROOT / "ProbLib"
KINDS = {"theorem": "thm", "proposition": "prop", "lemma": "lem", "corollary": "cor"}
# Layers. A new folder needs an entry here. A folder may import itself and folders of a strictly lower layer.
LAYERS = {
    "Analysis": 0, "LinearAlgebra": 0, "Operator": 1, "Probability": 1,
    "RandomMatrix.Spectral": 2, "RandomMatrix.Model": 2, "QVE": 2,
    "RandomMatrix.GlobalLaw": 4, "RandomMatrix.MomentMethod": 4,
    "RandomMatrix.DeterministicEquivalent": 4, "RandomMatrix.LocalLaw": 5,
    "RandomMatrix.DysonBrownian": 6, "RandomMatrix.Universality": 7,
    "RandomMatrix.EdgeUniversality": 8,
    "RandomMatrix.Tridiagonal": 3, "RandomMatrix.TracyWidom": 9}
FORBIDDEN = r"\b(sorry|admit|native_decide|axiom|opaque|unsafe|run_cmd|macro|macro_rules|syntax|elab|notation3?|partial|implemented_by|extern|set_option\s+(?!maxHeartbeats|linter)\S+)\b|#(eval|check|print)"
DECL = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|public|noncomputable|nonrec)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+(\S+)?", re.M)


def strip_comments(s):
    """Blank out comments and strings, keeping line structure."""
    out, i, depth = [], 0, 0
    while i < len(s):
        two = s[i:i + 2]
        if two == "/-":
            depth += 1; i += 2; continue
        if two == "-/" and depth:
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if s[i] == "\n" else ""); i += 1; continue
        if two == "--":
            while i < len(s) and s[i] != "\n":
                i += 1
            continue
        if s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append('""' + "\n" * s.count("\n", i, j)); i = j + 1; continue
        out.append(s[i]); i += 1
    return "".join(out)


def module_name(p):
    return ".".join(p.relative_to(ROOT).with_suffix("").parts)


def folder(name):
    """The entry of `LAYERS` that contains the module, or None."""
    return next((f for f in LAYERS if name.startswith(f"ProbLib.{f}.")), None)


def is_guide(p):
    """Whether the module is the guide of the folder of the same name."""
    return p.with_suffix("").is_dir()


def guide_errors(p, src):
    """Compare the imports of a guide, or of `ProbLib.lean`, with the contents of its folder."""
    d = p.with_suffix("")
    base = ".".join(d.relative_to(ROOT).parts)
    want = {f"{base}.{q.stem}" for q in d.iterdir() if q.suffix == ".lean" or q.is_dir()}
    have = re.findall(r"^public import (\S+)$", src, re.M)
    errs = [(p, 1, f"does not import {m}") for m in sorted(want - set(have))]
    errs += [(p, 1, f"imports {m}, which is not in its folder") for m in sorted(set(have) - want)]
    if have != sorted(have): errs.append((p, 1, "imports are not sorted"))
    if re.search(r"^(import|(@\[expose\] )?public section)", src, re.M):
        errs.append((p, 1, "a guide has only public imports and a docstring"))
    if not re.search(r"/-!\n# ", src): errs.append((p, 1, "missing `# Title` module docstring"))
    return errs


def tags(src):
    """Yield (offset, body) for each blueprint attribute, body up to the matching `]`."""
    for m in re.finditer(r'(?:@\[|, *|attribute \[)blueprint\b', src):
        i, depth, doc = m.end(), 1, False
        while i < len(src) and depth:
            if src.startswith("/--", i): doc = True; i += 3; continue
            if src.startswith("-/", i): doc = False; i += 2; continue
            if not doc:
                if src[i] == "[": depth += 1
                elif src[i] == "]": depth -= 1
            i += 1
        yield m.start(), src[m.end():i - 1]


def field(body, name):
    m = re.search(r"\(%s\s*:=\s*(/--(.*?)-/|\"(.*?)\")\s*\)" % name, body, re.S)
    return (m.group(2) or m.group(3) or "") if m else None


def main():
    everything = sorted(LIB.rglob("*.lean"))
    guides = [ROOT / "ProbLib.lean"] + [p for p in everything if is_guide(p)]
    allfiles = [p for p in everything if not is_guide(p)]
    chosen = [Path(a).resolve() for a in sys.argv[1:]] or guides + allfiles
    errs, labels, cites = [], {}, []
    for p in allfiles:
        src = p.read_text()
        for off, body in tags(src):
            line = src.count("\n", 0, off) + 1
            m = re.match(r'\??\s*"([^"]+)"', body)
            label = m.group(1) if m else None
            where = (p, line)
            bad = lambda t: errs.append((p, line, t))
            if not label:
                bad("blueprint tag without an explicit label"); continue
            if not re.fullmatch(r"(def|lem|prop|thm|cor|inst):[A-Za-z0-9_.-]+", label):
                bad(f"label {label!r} does not match kind:words-with-hyphens")
            if label in labels:
                bad(f"label {label!r} already used in {labels[label][0].name}")
            labels[label] = where
            for f in ("title", "statement"):
                if not field(body, f):
                    bad(f"{label}: missing {f}")
            env = field(body, "latexEnv")
            if not label.startswith("def:"):
                if not field(body, "proof"): bad(f"{label}: missing proof")
                if env not in KINDS: bad(f"{label}: latexEnv must be one of {sorted(KINDS)}")
                elif label.split(":")[0] not in (KINDS[env], "inst"):
                    bad(f"{label}: label prefix does not match latexEnv {env}")
            for f in ("title", "statement", "proof"):
                t = field(body, f) or ""
                if "\n" in t.strip(): bad(f"{label}: field {f} spans several lines")
                if f == "title" and "\\cref" in t: bad(f"{label}: \\cref in title")
                for g in re.findall(r"\\[cC]?ref\{([^}]*)\}", t):
                    for c in g.split(","): cites.append((p, line, label, c.strip()))
    for p, line, label, c in cites:
        if c not in labels: errs.append((p, line, f"{label}: \\cref to unknown label {c!r}"))
    content = (ROOT / "blueprint/src/content.tex").read_text()
    for p in guides:
        errs += guide_errors(p, p.read_text())
    for d in {p.parent for p in allfiles} - {p.with_suffix("") for p in guides}:
        errs.append((next(d.iterdir()), 1, "the folder has no guide"))
    for p in allfiles:
        name = module_name(p)
        if f"\\inputleanmodule{{{name}}}" not in content: errs.append((p, 1, "not placed in content.tex"))
    for name in re.findall(r"\\inputleanmodule\{([^}]*)\}", content):
        if not (ROOT / (name.replace(".", "/") + ".lean")).exists():
            errs.append((ROOT / "blueprint/src/content.tex", 1, f"unknown module {name}"))
    for p in allfiles:
        src, code = p.read_text(), strip_comments(p.read_text())
        if not src.startswith("/-\nCopyright (c)"): errs.append((p, 1, "missing copyright header"))
        if not re.search(r"^module$", code, re.M): errs.append((p, 1, "missing `module`"))
        if not re.search(r"^(@\[expose\] )?public section$", code, re.M): errs.append((p, 1, "missing public section"))
        if "@[expose] public section" in code and not any(
                m.group(1) not in ("theorem", "lemma") and "private" not in m.group(0)
                for m in DECL.finditer(code)):
            errs.append((p, 1, "`@[expose]` in a file without public definitions"))
        if not re.search(r"/-!\n# ", src): errs.append((p, 1, "missing `# Title` module docstring"))
        if re.search(r"^(public )?import Mathlib$", code, re.M): errs.append((p, 1, "imports all of Mathlib"))
        if src.count("\n") > 800: errs.append((p, 1, f"file of {src.count(chr(10))} lines"))
        mine = folder(module_name(p))
        if not mine: errs.append((p, 1, "folder is not in the layer table"))
        for m in re.finditer(r"^(?:public )?(?:meta )?import (ProbLib\.\S+)", code, re.M):
            other = folder(m.group(1))
            if is_guide(ROOT / (m.group(1).replace(".", "/") + ".lean")):
                errs.append((p, code.count("\n", 0, m.start()) + 1, f"imports the guide {m.group(1)}"))
            if mine and other and other != mine and LAYERS[other] >= LAYERS[mine]:
                errs.append((p, code.count("\n", 0, m.start()) + 1, f"{mine} may not import {other}"))
        body = re.sub(r"^.*import.*$", "", code, flags=re.M)
        for m in re.finditer(FORBIDDEN, body):
            errs.append((p, body.count("\n", 0, m.start()) + 1, f"forbidden: {m.group(0)}"))
        for k, l in enumerate(code.split("\n"), 1):
            if len(l) > 100: errs.append((p, k, f"code line of {len(l)} characters"))
        lines = src.split("\n")
        for m in DECL.finditer(code):
            k = code.count("\n", 0, m.start(1))
            if m.group(0).startswith("private"): continue
            back, j = "", k
            while j >= 0 and lines[j].strip() and k - j < 60: back = lines[j] + "\n" + back; j -= 1
            if "blueprint" not in back:
                errs.append((p, k + 1, f"no blueprint tag: {m.group(1)} {m.group(2)}"))
            if m.group(1) != "lemma" and "/--" not in back: errs.append((p, k + 1, f"no docstring: {m.group(1)} {m.group(2)}"))
    keep = set(chosen) | {ROOT / "blueprint/src/content.tex"}
    errs = [e for e in errs if e[0] in keep]
    for p, line, t in sorted(errs, key=lambda e: (str(e[0]), e[1])):
        print(f"{p.relative_to(ROOT)}:{line}: {t}")
    print(f"{len(allfiles)} modules, {len(guides)} guides, {len(labels)} blueprint nodes, {len(errs)} problems")
    sys.exit(bool(errs))


if __name__ == "__main__":
    main()
