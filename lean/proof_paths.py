#!/usr/bin/env python3
"""Explain proof paths between named Lean declarations.

After building Paper and Unconditional, run from lean/:
  lake env python3 -B proof_paths.py --export paths.jsonl.gz
  python3 -B proof_paths.py --index paths.jsonl.gz --against audit/Release-replay.txt
  python3 -B proof_paths.py --index paths.jsonl.gz --why Paper.ReleaseEncoding.complete Paper.NewDepth.uniform_scale
  python3 -B proof_paths.py --index paths.jsonl.gz --routes > routes.jsonl

By default each step follows a constant in a theorem proof or definition
body. --types also admits declaration types and inductive constructors.
A path records syntactic use, which can include implicit arguments. It
does not prove logical necessity. Imported names are leaves. The reader
uses existing objects. Use verify_paper.py for the independent cold build.
"""
from __future__ import annotations

import argparse
from collections import deque
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import zlib


ROOT = Path(__file__).resolve().parent
SCHEMA = "lean-project-paths-v1"
# Standalone read-only inspector. No declarations are added to the libraries.
READER = r"""
import Lean

/-!
# Trace direct project references in the kernel environment

Use the same declaration cases as Lean.Util.CollectAxioms in Lean 4.19.
Keep statement, body and inductive-constructor references distinct. Private
and generated declarations are included even without a source range.
The graph stops at imports outside the four project libraries. The separate
Replay.lean program checks transitive axioms and replays proof terms.
-/
set_option autoImplicit false
open Lean

private def belongs (m : Name) : Bool :=
  m == `BandNoiseAudit || #[`Paper, `FinalLayer, `Unconditional].any (·.isPrefixOf m)

private def kind (c : ConstantInfo) : String :=
  match c with
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .axiomInfo _ => "axiom"

private def exportGraph : MetaM Unit := do
  let env ← getEnv
  let modules := (env.header.moduleNames.zip env.header.moduleData).filter (belongs ·.1)
  let refs := fun (xs : Array Name) => (xs.map (·.toString)).qsort (· < ·)
  let mut done : NameSet := {}
  for (m, data) in modules do
    IO.println (Json.arr #[toJson m.toString]).compress
    for info in data.constants do
      let n := info.name
      if info.isUnsafe || info.isPartial || done.contains n then continue
      done := done.insert n
      let some c := env.toKernelEnv.find? n | throwError "Missing kernel declaration {n}"
      if c.isUnsafe || c.isPartial then throwError "Inconsistent declaration {n}"
      let stmt := match c with
        | .axiomInfo _ | .quotInfo _ => #[]
        | _ => refs c.type.getUsedConstants
      let body := match c with
        | .thmInfo a => refs a.value.getUsedConstants
        | .defnInfo a => refs a.value.getUsedConstants
        | .opaqueInfo a => refs a.value.getUsedConstants
        | _ => #[]
      let ctors := match c with
        | .inductInfo a => refs a.ctors.toArray
        | _ => #[]
      let range ← findDeclarationRanges? n
      let row := Json.arr #[toJson n.toString, toJson m.toString, toJson (kind c),
        toJson (range.map (·.selectionRange.pos.line)), toJson stmt, toJson body, toJson ctors]
      IO.println row.compress

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw <| IO.userError "Expected no arguments"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Paper}, {module := `Unconditional},
    {module := `FinalLayer}, {module := `BandNoiseAudit}] {}
  let _ ← exportGraph.toIO { fileName := "<paths>", fileMap := default } { env := env }
"""


def _text(value):
    return isinstance(value, str) and bool(value)


def rows(lines):
    """Keep declarations with no source position and allow empty umbrella modules."""
    modules, graph = set(), {}
    owner = None
    for line in lines:
        item = json.loads(line)
        if not isinstance(item, list) or len(item) not in (1, 7) or not _text(item[0]):
            raise ValueError("bad dependency record")
        name = item[0]
        if len(item) == 1:
            if name in modules:
                raise ValueError("duplicate module " + name)
            owner = name
            modules.add(name)
            continue
        _, mod, kind, pos, stmt, body, ctors = item
        if (owner is None or mod != owner or name in graph or
                kind not in ("def", "theorem", "opaque", "inductive", "constructor", "recursor") or
                (pos is not None and (type(pos) is not int or pos <= 0)) or
                (kind != "inductive" and ctors) or
                (kind not in ("def", "theorem", "opaque") and body)):
            raise ValueError("inconsistent declaration " + name)
        for part in (stmt, body, ctors):
            if not isinstance(part, list) or not all(map(_text, part)) or len(set(part)) != len(part):
                raise ValueError("bad references for " + name)
        graph[name] = (mod, kind, pos, stmt, body, ctors)
    if not graph:
        raise ValueError("empty graph")
    return modules, graph


def search(graph, root, targets, types=False):
    """One breadth-first search per root. Edges never continue through external imports."""
    if root not in graph:
        raise ValueError("unknown project declaration " + root)
    unseen = set(targets) - {root}
    todo, parent = deque([root]), {root: None}
    edges = [(4, "body")]
    if types:
        edges.extend([(3, "type"), (5, "constructor")])
    while unseen and todo:
        here = todo.popleft()
        for i, kind in edges:
            for name in graph[here][i]:
                if name in parent or (name not in graph and name not in unseen):
                    continue
                parent[name] = here, kind
                unseen.discard(name)
                if name in graph:
                    todo.append(name)
    if unseen:
        raise ValueError("no matching path from " + root + " to " + ", ".join(sorted(unseen)))
    return parent


def route(meta, graph, parent, target):
    result = []
    name = target
    while True:
        edge = parent[name]
        step = {"name": name, "via": edge[1] if edge else None}
        if name in graph:
            mod, kind, line = graph[name][:3]
            step.update(kind=kind, file=meta["modules"][mod], line=line)
        else:
            step.update(kind="external", file=None, line=None)
        result.append(step)
        if not edge:
            return result[::-1]
        name = edge[0]


def checked_routes(meta, graph):
    """Proof bodies alone must suffice for every expected dependency."""
    for root, targets in meta["checks"].items():
        if not targets or root not in graph or graph[root][1] != "theorem":
            raise ValueError("invalid root " + root)
        parent = search(graph, root, targets)
        for target in targets:
            if target == root:
                raise ValueError("self dependency " + root)
            yield route(meta, graph, parent, target)


def summary(meta, graph):
    lengths = [len(steps) - 1 for steps in checked_routes(meta, graph)]
    return {"source_sha256": meta["source_sha256"], "modules": len(meta["modules"]),
            "constants": len(graph), "theorems": sum(v[1] == "theorem" for v in graph.values()),
            "roots": len(meta["checks"]), "body_paths": len(lengths), "max_steps": max(lengths)}


def compare_log(meta, stats, text):
    """Cross-check counts, source fingerprint and every ordered dependency list."""
    n = stats["constants"]
    expected = [f"Dependency check: {r} uses #[{', '.join(t)}]" for r, t in meta["checks"].items()]
    lines = text.splitlines()
    if ([x for x in lines if x.startswith("Dependency check:")] != expected or
            f'{stats["modules"]} modules, {n} constants, {stats["theorems"]} theorem constants' not in lines or
            f'Scanned {stats["modules"]} files. Lean source SHA256 {meta["source_sha256"]}' not in lines or
            f"Kernel replay passed for {n} constants" not in lines):
        raise ValueError("dependency graph and replay log disagree")


def encode(meta, raw):
    header = json.dumps(meta, ensure_ascii=False, separators=(",", ":")).encode() + b"\n"
    body = header + raw
    footer = json.dumps({"sha256": sha256(body).hexdigest()}).encode() + b"\n"
    return gzip.compress(body + footer, compresslevel=5, mtime=0)


def read_index(path):
    # Check accidental corruption. Authenticate any downloaded snapshot separately.
    raw = gzip.decompress(path.read_bytes())
    body, digest, end = raw.rsplit(b"\n", 2)
    body += b"\n"
    if end or json.loads(digest) != {"sha256": sha256(body).hexdigest()}:
        raise ValueError("path index checksum mismatch")
    first, data = body.split(b"\n", 1)
    meta = json.loads(first)
    if (not isinstance(meta, dict) or meta.get("schema") != SCHEMA or
            not isinstance(meta.get("modules"), dict) or not all(map(_text, meta["modules"].values())) or
            not isinstance(meta.get("checks"), dict) or not meta["checks"] or
            not isinstance(meta.get("source_sha256"), str) or
            not re.fullmatch("[0-9a-f]{64}", meta["source_sha256"])):
        raise ValueError("invalid path index header")
    for root, targets in meta["checks"].items():
        if (not _text(root) or not isinstance(targets, list) or not targets or
                not all(map(_text, targets)) or len(targets) != len(set(targets))):
            raise ValueError("invalid dependency list")
    modules, graph = rows(data.splitlines())
    if modules != meta["modules"].keys():
        raise ValueError("module inventory mismatch")
    return meta, graph


def export(path):
    if path.exists():
        raise FileExistsError(f"refusing to replace {path}")
    import verify
    import verify_paper

    sources = verify.inventory(["FinalLayer", verify.BAND, "Paper", "Unconditional"])[0]
    raw = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "--run", "--stdin"],
                         input=READER.encode(), check=True, cwd=ROOT, stdout=subprocess.PIPE).stdout
    modules, graph = rows(raw.splitlines())
    if modules != sources.keys():
        raise ValueError("loaded modules and project manifest disagree")
    paths = {m: ((verify.BAND_DIR if m == verify.BAND else Path()) / verify.source_path(m)).as_posix()
             for m in sorted(sources)}
    sizes = {m: len(b.splitlines()) for m, b in sources.items()}
    for mod, _, pos, *_ in graph.values():
        if pos is not None and pos > sizes[mod]:
            raise ValueError("source position out of bounds in " + mod)
    meta = {"schema": SCHEMA, "source_sha256": verify.fingerprint(sources),
            "modules": paths, "checks": verify_paper.PATHS}
    stats = summary(meta, graph)
    data = encode(meta, raw)
    with path.open("xb") as output:
        output.write(data)
    return stats


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=Path, help="build a new .jsonl.gz index with Lean")
    mode.add_argument("--index", type=Path, help="query an existing index using Python alone")
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--why", nargs=2, metavar=("ROOT", "TARGET"), help="show a shortest path as JSON")
    action.add_argument("--routes", action="store_true", help="print all checked body paths as JSON Lines")
    action.add_argument("--against", type=Path, help="compare with a joint kernel replay log")
    parser.add_argument("--types", action="store_true", help="allow types and constructors in --why")
    args = parser.parse_args(argv)
    if args.types and not args.why:
        parser.error("--types requires --why")
    if args.export and (args.why or args.routes or args.against):
        parser.error("queries require --index")
    try:
        if args.export:
            print(json.dumps(export(args.export)))
            return 0
        meta, graph = read_index(args.index)
        if args.why:
            root, target = args.why
            parent = search(graph, root, [target], args.types)
            print(json.dumps(route(meta, graph, parent, target), ensure_ascii=False, indent=2))
        elif args.routes:
            for steps in checked_routes(meta, graph):
                print(json.dumps(steps, ensure_ascii=False))
        else:
            stats = summary(meta, graph)
            if args.against:
                compare_log(meta, stats, args.against.read_text(encoding="utf-8"))
                stats["replay_log_matched"] = True
            print(json.dumps(stats))
        return 0
    except (ValueError, OSError, EOFError, zlib.error, subprocess.CalledProcessError) as err:
        print(f"Path lookup failed: {err}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
