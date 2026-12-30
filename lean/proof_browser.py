"""Render the project-local dependency references and source behind every audited theorem.

The pretty types, project names and source ranges come from the same Lean
environment. The explorer is for navigation. See audit/Replay.lean for the
authoritative, exhaustive logical checks on the imported proof objects.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent

GRAPH = r"""
import Paper
open Lean
run_meta do
  let env ← getEnv
  let requested := ("__NAMES__".splitOn " ").foldl (fun s n => s.insert n.toName) ({} : NameSet)
  let proj (m : Name) := Name.isPrefixOf `Paper m || Name.isPrefixOf `FinalLayer m || m == `BandNoiseAudit
  let localRef (n : Name) := match env.getModuleIdxFor? n with
    | some i => proj env.header.moduleNames[i.toNat]!
    | none => false
  let names (xs : Array Name) := (xs.filter localRef).map (·.toString)
  let mut saved : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if proj mod then
      for info in data.constants do
        let n := info.name
        if info.isUnsafe || info.isPartial || saved.contains n then continue
        let kind := match info with
          | .thmInfo _ => "thm"
          | .defnInfo _ => "def"
          | .inductInfo _ => "type"
          | _ => "omit"
        if kind == "omit" then continue
        let uses := match info.value? with
          | some x => names x.getUsedConstants
          | none => #[]
        saved := saved.insert n
        let loc ← findDeclarationRanges? n
        let (a,b) := match loc with
          | some r => (r.range.pos.line, r.range.endPos.line)
          | none => (0,0)
        let mut pretty := ""
        if requested.contains n then
          pretty := (← Meta.ppExpr info.type).pretty 108
        let row := Json.arr #[toJson n.toString, toJson mod.toString, toJson a, toJson b,
          toJson kind, toJson pretty, toJson (names info.type.getUsedConstants), toJson uses]
        IO.println row.compress
"""


def inspect(refs):
    code = GRAPH.replace("__NAMES__", " ".join(refs))
    output = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "--stdin"],
                            input=code, text=True, cwd=ROOT, check=True, stdout=subprocess.PIPE)
    return catalogue(refs, output.stdout)


def records(text):
    seen = set()
    for raw in text.splitlines():
        n, mod, a, b, kind, signature, base, proof = json.loads(raw)
        if n in seen:
            raise ValueError(f"duplicate graph declaration {n}")
        if mod != "BandNoiseAudit" and not re.fullmatch(r"(Paper|FinalLayer)(\.\w+)*", mod):
            raise ValueError(f"outside project {mod}")
        if not (a == b == 0 or 0 < a <= b):
            raise ValueError(f"invalid source lines for {n}")
        seen.add(n)
        yield n, mod, a, b, kind, signature, base, proof


def catalogue(refs, output):
    # Keep one copy of each file. Generated equations and proof helpers
    # without source locations need no separate panel in the reader.
    all_rows = list(records(output))
    source = {}
    addressable = {}
    for n, mod, a, b, kind, signature, base, proof in all_rows:
        if n in refs:
            if kind != "thm" or [mod, a, b] != refs[n] or not signature:
                raise ValueError(f"inconsistent Lean records for {n}")
        if not a:
            continue
        if mod not in source:
            path = (Path("../proof-optimizations/2026-12-24_214417/BandNoiseAudit.lean")
                    if mod == "BandNoiseAudit" else Path(*mod.split(".")).with_suffix(".lean"))
            source[mod] = [path.as_posix(), (ROOT / path).read_text().splitlines()]
        if b > len(source[mod][1]):
            raise ValueError(f"range outside file for {n}")
        addressable[n] = [mod, a, b, kind, signature]
    if refs.keys() - addressable.keys():
        raise ValueError("mapped theorem without a source range")
    symbols = sorted(addressable)
    indexes = {n: i for i, n in enumerate(symbols)}
    for n, mod, a, b, kind, signature, base, proof in all_rows:
        if n not in addressable:
            continue
        # A direct use has to be visible in the elaborated type or proof.
        # Synthetic helpers and external dependencies are omitted in this view.
        direct = {indexes[x] for x in base if x in indexes and x != n}
        body = {indexes[x] for x in proof if x in indexes and x != n} - direct
        addressable[n].extend((sorted(direct), sorted(body)))
    return {"modules": source, "symbols": symbols, "lean": addressable}
