#!/usr/bin/env python3
"""Check the hand-written source map and resolve its references in Lean 4.

The table maps mathematical content manually. Contiguity is a coverage
test, not a semantic equivalence checker for TeX and Lean. All referenced
names must resolve to project theorems with source ranges. The joint
verifier separately replays the entire project from fresh object files.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
TABLE = "audit/Claims.tsv"
FILES = {"main": "../paper/main.tex", "SM": "../paper/SM.tex"}
INPUTS = {
    FILES["main"]: "4143a4bcb1946e88c61b6f769487756e64f5ee51e8f01a0e6905a94761f08927",
    FILES["SM"]: "5ff51e578dd65d10c996a289f66de9c5201131a06ece70c1f565e233b4501bfc",
    # Pin linked inputs for drift detection. Only FILES enter the line map.
    "../paper/figures-main/figures.tex": "44f47709d6feaddf48dd9485fc34b5103979cffcc7964f243c45edfeebe79d41",
    "../paper/figures-SM/Lemma2-figures.tex": "8b7b1ec096a1802233c192f0688e2474c1822cf32ae75999e003aa8b097eeaf2",
    "../paper/figures-SM/SM-block-figures.tex": "e7a4455dfbdc5e53066ad6416f10dd24f7d4008a1e82e562b4398d345f6661ff",
    "../paper/figures-main/Fig3.png": "63da11d0f1afc695d4c57daaffef6fa29408a4436aca705e33a6073f73636156",
    "../paper/figures-main/Fig4.pdf": "bb5b3bfaba17a31de8404b871f6b8e60541f8c4b4c344bf26c852b2c53553563",
    "../paper/figures-SM/Lemma2-Pauli.pdf": "e024a9ed43629cda012e4569d7bc88a3d6709d56d34ccd1a53cd7fc3630345ca",
    "../paper/figures-SM/calibration-83q.pdf": "a1a9f35d076777c5c97ff17a512038dd89fa07a1b616df010365de0be9d1b20c",
    "../paper/figures-SM/fig_window.pdf": "6cce6798bb6ae425319ed1785e03a29a42644ea5fd8262100d825aef235bd23d",
    "../paper/figures-SM/fig_losses.pdf": "beb5faa3284f486c7c0ad758aa3179faaa093759cb8f6824e5f860bf36d28e29",
    "../paper/figures-SM/fig_channels.pdf": "462e6778b7b24ff2d90334390fb05178c8c4eb43d5590bbfb0d18fecb5319715",
    "../paper/figures-SM/fig_runtime_v100.pdf": "498b577d5b9d9da659b8fd58d0e4662bdbd9315a216a60cf7aa0656366408508",
    "../paper/references.bib": "12daaf82c0702c8c3100ba51dfbffbcafd12e9fc2101a883f6341e0ce7bc1029",
    "../paper/depolarizing.dat": "cc88bbda692c05691fc2d9a9774d82fc4bb80cbf8e19f314c7ecab22ec3c822a",
    "../paper/damping.dat": "d38614d93d7f00dd72ca9aab52bd59ff9b86c40ad8a360f9eceacf4ad9946809",
    "../paper/figures-main/Fig1.png": "2f7393094fec3ce557c9db1c1e5461582afff56819f07ee385572017d2dc5448",
    TABLE: "04f644dddf340d6cf5565ac2e1e6e3030c497817fb48afa3400d7c6d29263d16",
}
STATUS = ("checked", "derived", "empirical", "external", "context", "open")
THEOREM = re.compile(r"(?:FinalLayer|Paper|BandAudit|CoreReview)(?:\.[A-Za-z_][A-Za-z_0-9]*)+")
STATED = re.compile(r"\\begin\{(theorem|lemma|auxlemma|corollary|proposition)\}")


@dataclass(frozen=True)
class Claim:
    source: str
    start: int
    end: int
    status: str
    title: str
    names: tuple[str, ...]
    note: str


def read_inputs() -> dict[str, bytes]:
    result = {}
    for name in INPUTS:
        path = ROOT / name
        if path.is_symlink():
            raise ValueError(f"unexpected symlink {name}")
        result[name] = path.read_bytes()
    return result


def parse(table: str, sources: dict[str, list[str]]) -> list[Claim]:
    expected = [(s, i+1) for s in FILES for i in range(len(sources[s]))]
    return parse_ranges(table, {s: len(lines) for s, lines in sources.items()}, expected)


def parse_ranges(table: str, lengths: dict[str, int], expected: list[tuple[str, int]]) -> list[Claim]:
    """Check a line-by-line map against its independently supplied ordered scope."""
    actual, rows = [], []
    for index, line in enumerate(table.splitlines(), 1):
        fields = line.split("\t")
        if len(fields) != 7 or not all(f.strip() and f.strip() == f for f in fields):
            raise ValueError(f"row {index} must have seven complete fields")
        src, begin, end, kind, title, refs, note = fields
        if src not in lengths or kind not in STATUS or not begin.isdecimal() or not end.isdecimal():
            raise ValueError(f"bad location or status on row {index}")
        lo, hi = int(begin), int(end)
        if not 1 <= lo <= hi <= lengths[src]:
            raise ValueError(f"invalid interval on row {index}")
        names = () if refs == "-" else tuple(refs.split(" "))
        if (len(set(names)) != len(names) or any(not THEOREM.fullmatch(n) for n in names)
                or (kind in ("checked", "derived") and not names)):
            raise ValueError(f"invalid theorem list on row {index}")
        actual.extend((src, i) for i in range(lo, hi+1))
        rows.append(Claim(src, lo, hi, kind, title, names, note))
    if actual != expected:
        raise ValueError("coverage gap, overlap, wrong order or incomplete source range")
    return rows


def stated(sources, rows):
    """Every active, named or unnamed theorem environment has a mapped result."""
    intervals = []
    for src, lines in sources.items():
        for i, raw in enumerate(lines, 1):
            m = STATED.search(raw.split("%", 1)[0])
            if not m:
                continue
            end = r"\end{" + m[1] + "}"
            stop = next((j for j, line in enumerate(lines[i-1:], i)
                         if end in line.split("%", 1)[0]), None)
            if stop is None or not any(row.source == src and row.start <= stop and i <= row.end
                                       and row.status in ("checked", "derived") and row.names
                                       for row in rows):
                raise ValueError(f"unmapped {m[1]} at {src} line {i}")
            intervals.append((src, i, stop, m[1]))
    return intervals


ENVIRONMENTS = [
    ("main", 233, 235, "浅层随机电路采样",
     ("Paper.Article.complete",
      "Paper.Article.main",
      "Paper.Article.binary_accuracy",)),
    ("main", 353, 355, "固定数目遗漏的理想边缘",
     ("Paper.CyclePrecision.fixed_threshold",
      "Paper.CyclePrecision.fixed_article",)),
    ("main", 367, 370, "一般读出信道",
     ("Paper.ReviewBlockorder.channel",
      "Paper.Article.readout",
      "Paper.RouteNonunital.readout",)),
    ("main", 378, 380, "全局观测量估计",
     ("Paper.Article.product_basis",
      "Paper.Article.global_observable",)),
    ("SM", 124, 138, "保留结果的采样",
     ("Paper.DepthProof.retained",
      "Paper.ArticleWindow.literal_mean",
      "Paper.ReviewOracle.sampling",
      "Paper.RouteCostModel.physical",)),
    ("SM", 544, 546, "连通分量交换",
     ("Paper.CycleCircuit.WalshCost.exchange",
      "Paper.ReviewBandchain.measurement_exchange",)),
    ("SM", 580, 587, "局部抑制与分离矩形",
     ("Paper.ReviewS8squareCyclic.fourth_root_local",
      "Paper.ReviewS8squareCyclic.fourth_root_family",)),
    ("SM", 641, 648, "终端电路和外部记录",
     ("Paper.ReviewSlideCyclic.terminal_disintegration",
      "Paper.ReviewSlideCyclic.Record.born_weights",)),
    ("SM", 800, 802, "输入端支撑限制",
     ("Paper.ReviewSlideCyclic.Setup.restricted_comparison",
      "Paper.ReviewSlideCyclic.Setup.mixed_input",)),
    ("SM", 875, 881, "增长区域的碰撞估计",
     ("Paper.ReviewSlide.Box.scheduledMidpoint_estimate",
      "Paper.ReviewSlideCyclic.Setup.midpoint",)),
    ("SM", 1024, 1029, "受约束历史的权重",
     ("Paper.ReviewSlide.Box.history_mass",
      "Paper.ReviewSlide.Box.cost",)),
    ("SM", 1174, 1180, "联合缺陷估计",
     ("Paper.RouteRectangles.fourth_root_joint",)),
    ("SM", 1191, 1196, "相互分离的暴露侧边",
     ("Paper.RouteRectangles.sides_all_sizes",)),
    ("SM", 1239, 1245, "Walsh 乘子的乘积代价",
     ("Paper.RouteRectangles.physical_product",)),
    ("SM", 1323, 1328, "平面分离",
     ("Paper.RouteDual.planar",)),
    ("SM", 1350, 1352, "路径一侧的边界",
     ("Paper.RouteDual.path_boundary_curve",)),
    ("SM", 1684, 1693, "单比特比较",
     ("Paper.CycleCircuit.uniform_special_prior_loss",
      "Paper.BlockDeletion.prior_loss",)),
    ("SM", 1982, 1989, "一般末层噪声",
     ("Paper.ReviewBlockorder.cptp_iff",
      "Paper.ReviewBlockorder.channel",
      "Paper.RouteNonunital.effective_eq",)),
    ("SM", 2019, 2025, "固定缺失数的采样",
     ("Paper.CyclePrecision.fixed_threshold",
      "Paper.ReviewOracle.original_fixed",)),
    ("SM", 2098, 2107, "乘积基采样和估计",
     ("Paper.Article.observable_proposition",
      "Paper.Article.readout",)),
    ("SM", 2264, 2279, "全连接电路的均匀采样",
     ("Paper.AllToAll.uniform_sampling_log",
      "Paper.AllToAll.uniform_sampling_exists",)),
    ("SM", 2805, 2807, "行采样器的显式充分深度",
     ("Paper.LiteralScale.uniform_scale",
      "Paper.DepthProof.retained",
      "Paper.ArticleWindow.explicit",)),
]


def anchors(rows, claims):
    actual = [(s, a, b) for s, a, b, _ in claims]
    if actual != [entry[:3] for entry in ENVIRONMENTS]:
        raise ValueError("changed theorem coordinates")
    # The closing marker in main and the introductory words in S7 carry no claim.
    nonclaims = {("main", 370), ("SM", 2098), ("SM", 2099)}
    covered = {(r.source, j) for r in rows if r.status in ("checked", "derived") and r.names
               for j in range(r.start, r.end + 1)}
    for s, a, b, title, proofs in ENVIRONMENTS:
        missing = {(s, j) for j in range(a, b + 1)} - nonclaims - covered
        if missing:
            raise ValueError(f"unmapped theorem lines: {sorted(missing)}")
        linked = {name for r in rows if r.source == s and r.start <= b and a <= r.end
                  and r.status in ("checked", "derived") for name in r.names}
        if not proofs or set(proofs) - linked:
            raise ValueError(f"missing primary proof at {s} line {a} for {title}")


def validate(inputs: dict[str, bytes]):
    for name, digest in INPUTS.items():
        if sha256(inputs[name]).hexdigest() != digest:
            raise ValueError(f"source or claim map changed since review: {name}")
    sources = {s: inputs[f].decode().splitlines() for s, f in FILES.items()}
    rows = parse(inputs[TABLE].decode(), sources)
    claims = stated(sources, rows)
    if Counter(c[0] for c in claims) != {"main": 4, "SM": 18}:
        raise ValueError("changed inventory of theorem environments")
    anchors(rows, claims)
    return rows, sources, claims


INDEX = r"""
open Lean
run_meta do
  let env ← getEnv
  for word in "__NAMES__".splitOn " " do
    let n := word.toName
    let some (.thmInfo _) := env.find? n | throwError "not a theorem {n}"
    let some idx := env.getModuleIdxFor? n | throwError "missing module {n}"
    let some loc ← findDeclarationRanges? n | throwError "missing range {n}"
    IO.println s!"{n} {env.header.moduleNames[idx.toNat]!} {loc.range.pos.line} {loc.range.endPos.line}"
"""


def script(rows):
    names = sorted({n for row in rows for n in row.names})
    if not names or not all(THEOREM.fullmatch(n) for n in names):
        raise ValueError("missing or malformed theorem names")
    return names, "import Paper\n" + INDEX.replace("__NAMES__", " ".join(names))


def locations(names: list[str], output: str):
    result = {}
    for line in output.splitlines():
        name, mod, a, b = line.split(" ")
        if name in result or not 1 <= int(a) <= int(b):
            raise ValueError(f"ambiguous source for {name}")
        if mod == "Paper.VacuityAudit" or name.startswith("Paper.VacuityAudit."):
            raise ValueError(f"negative control is not a manuscript proof: {name}")
        if mod != "BandNoiseAudit" and not re.fullmatch(r"(Paper|FinalLayer)(\.\w+)*", mod):
            raise ValueError(f"non-project theorem {name}")
        result[name] = [mod, int(a), int(b)]
    if list(result) != names:
        raise ValueError("missing or reordered Lean theorem locations")
    return result


def summary(rows, sources, claims, refs):
    stats = Counter(row.status for row in rows)
    return (f"{len(rows)} ranges cover {sum(map(len, sources.values()))} lines, "
            f"{len(claims)} theorem environments, {len(refs)} distinct Lean theorem references.\n"
            + ", ".join(f"{s} {stats[s]}" for s in STATUS) + ".")


def check(inputs, run, env):
    rows, sources, claims = validate(inputs)
    names, code = script(rows)
    output = run(["lean", "-j1", "-DwarningAsError=true", "--stdin"], env=env, stdin=code)
    refs = locations(names, output)
    return summary(rows, sources, claims, refs)


LABELS = {"checked": "已形式化", "derived": "修订说明", "empirical": "实验数据",
          "context": "定义与说明", "external": "外部引用", "open": "待解决"}


def payload(rows, sources, refs):
    """Bundle the checked ranges and the corresponding original Lean source."""
    from proof_browser import inspect
    result = inspect(refs)
    sections = {"main": [(1, "前置页"), (125, "摘要"), (135, "引言"), (216, "主要结果"),
                         (327, "实验"), (346, "应用"), (385, "讨论"), (407, "方法"),
                         (574, "文末")],
                "SM": [(1, "前置页"), (97, "S1"), (227, "S2"), (422, "S3"), (1554, "S4"),
                       (1980, "S5"), (2016, "S6"), (2088, "S7"), (2223, "S8"),
                       (2415, "S9"), (2675, "S10"), (2803, "S11"), (3320, "文末")]}
    entries = []
    for r in rows:
        label = [t for i, t in sections[r.source] if i <= r.start][-1]
        section = ("正文 " if r.source == "main" else "补充 ") + label
        entries.append(dict(vars(r), section=section))
    return dict(result, entries=entries, sources=sources, labels=LABELS, anchors=ENVIRONMENTS)


def render(target, rows, sources, claims, refs):
    data = json.dumps(payload(rows, sources, refs), ensure_ascii=False, separators=(",", ":"))
    # Quoted text from the manuscript cannot close or inject a script element.
    data = data.replace("&", "\\u0026").replace("<", "\\u003c").replace(">", "\\u003e")
    numbers = [len(claims), len(rows), len(refs), sum(map(len, sources.values()))]
    text = PAGE.replace("%%COUNTS%%", "　".join(f"<b>{v:,}</b> {name}" for v, name in
                        zip(numbers, ["项定理、引理及推论", "段核对记录", "个不同 Lean 定理", "行原稿"])))
    target.write_text(text.replace("%%DATA%%", data), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", type=Path, help="also write an offline bilingual proof browser")
    parser.add_argument("--sources-only", action="store_true", help="skip Lean name resolution")
    args = parser.parse_args()
    if args.sources_only and args.html:
        parser.error("--html requires Lean name resolution")
    rows, sources, claims = validate(read_inputs())
    names, code = script(rows)
    if args.sources_only:
        print("Source-only check. Lean declarations were not resolved.")
        print(summary(rows, sources, claims, names))
        return
    output = subprocess.run(["lean", "-j1", "-DwarningAsError=true", "--stdin"],
                            input=code, text=True, cwd=ROOT, check=True, stdout=subprocess.PIPE)
    refs = locations(names, output.stdout)
    print(summary(rows, sources, claims, refs))
    if args.html:
        if args.html.suffix.lower() != ".html":
            parser.error("--html requires a .html file")
        render(args.html, rows, sources, claims, refs)


PAGE = r"""<!doctype html>
<html lang="zh-Hans">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'">
<title>逐段核对 · Vanishing noise erases quantum sampling advantage</title>
<style>
*{box-sizing:border-box}
body{margin:0;background:#f4f5f8;color:#172a43;font:15px/1.65 system-ui,-apple-system,sans-serif}
header{background:#132941;color:white;padding:22px max(22px,4vw)}
small,footer{color:#526881}header small{color:#93dbcb;font-weight:700;letter-spacing:.07em}
h1{font-size:clamp(19px,2vw,28px);margin:5px 0;font-family:Georgia,serif;font-weight:500}
header p{margin:0;color:#c7d9e7;font-size:14px}header b{color:white;font-size:18px}
main{width:min(1600px,94vw);margin:16px auto}
.controls,nav,.tools{display:flex;align-items:center;flex-wrap:wrap;gap:8px}
button,select,input{font:inherit;border:1px solid #bac8d6;background:white;color:inherit;border-radius:6px;padding:6px 10px}
button,select,summary{cursor:pointer}button:hover,button:focus,summary:hover{color:#06665a;background:#e9f8f2}
button:disabled{opacity:.4;cursor:auto}input{flex:1;min-width:240px}
nav{margin:10px 0}nav button{font-size:13px;background:#e8eef4;border:0}
.panel{display:grid;grid-template-columns:minmax(270px,29%) minmax(0,1fr);gap:15px}
#list,article{background:#fff;border:1px solid #d6dfe8;border-radius:10px;overflow:auto;height:clamp(470px,calc(100vh - 332px),1250px)}
#list button{display:block;width:100%;text-align:left;border-radius:0;border:0;border-bottom:1px solid #e0e6eb;
font-size:14px;line-height:1.5;padding:12px 13px;border-left:4px solid transparent}
#list .selected{background:#e8f5f1;border-left-color:#138674;color:#005f51}
.mark{display:inline-block;background:#e7eef5;color:#355273;padding:1px 6px;border-radius:4px;font-size:12px}
.checked{background:#def4e9;color:#116044}.derived{background:#eae6ff;color:#523d86}
.empirical{background:#fff0d4;color:#8d5810}.open{background:#ffe4e4;color:#a22}
article{padding:18px 22px}h2{font-size:22px;line-height:1.35;margin:14px 0 8px}h3{font-size:15px;color:#345d7a}
article p{max-width:96ch;margin:3px 0 18px}pre{font:13px/1.58 ui-monospace,Menlo,monospace;white-space:pre-wrap;
overflow-wrap:anywhere;tab-size:2;background:#f4f7f9;border-radius:6px;padding:14px;max-height:340px;overflow:auto}
summary{font:14px/1.6 ui-monospace,Menlo,monospace;overflow-wrap:anywhere;padding:5px;color:#094c73}
details{border-bottom:1px solid #e1e6ec;padding:4px 0}
details pre{background:#142a43;color:#e1f5f1;max-height:55vh}
.tools span:last-child{margin-left:auto}footer{font-size:13px;margin:10px 0}
@media(max-width:800px){.panel{display:block}#list{height:185px}article{height:auto;margin-top:12px;padding:14px}
input{flex-basis:100%}header{padding:16px}main{width:94vw}h2{font-size:19px}}
#topics{max-width:100%;font-size:14px}
#navdecl{max-width:min(1090px,95vw);width:100%;height:min(84vh,900px);border:1px solid #a9bec9;
border-radius:12px;color:#193650;box-shadow:0 20px 65px #11294040;padding:0}
#navdecl::backdrop{background:#0a1b32a0}
#navigation{position:sticky;top:0;z-index:1;background:#fff;border-bottom:1px solid #d5e2e5;padding:12px 18px}
#navigation input{font:13px Menlo,monospace;min-width:160px}
#detail{padding:0 20px 26px;overflow-wrap:anywhere}#detail pre{max-height:none}
#detail h2{font:18px/1.5 ui-monospace,Menlo,monospace}
.dark{background:#142a43;color:#e1f5f1}
.connections{display:flex;flex-wrap:wrap;gap:.4em}
.connections button{font:13px/1.5 ui-monospace,Menlo,monospace;max-width:100%;overflow-wrap:anywhere;text-align:left}
.anchor{background:#f1f6ff;border:1px solid #cfdfef;padding:6px 14px 14px;border-radius:7px}
.anchor h3{margin:7px 0 4px}
.notice{color:#8a3011;background:#ffefe6;border-left:4px solid #b94919;padding:8px 10px;line-height:1.55}
#record .node{font-size:13px;margin-top:5px}
.controls{max-width:100%}
button:focus-visible, summary:focus-visible{outline:3px solid #089588;outline-offset:2px}
@media (max-width:650px){#navigation input{order:4;flex:1 1 100%}#detail{padding:0 12px 12px}}
</style>
</head>
<body>
<header><small>LEAN 4.19　/　论文与证明逐段核对</small>
<h1>Vanishing noise erases quantum sampling advantage</h1>
<p>%%COUNTS%%</p></header>
<main>
<div class="controls">
<input type="search" aria-label="搜索" id="query" placeholder="搜索标题、原文、定理名，或输入 SM 2805">
<select id="section" aria-label="章节"><option value="">全部章节</option></select>
<select id="status" aria-label="证据类型"><option value="">全部证据</option></select>
<button id="clear">清空筛选</button></div>
<nav aria-label="快速定位"><select id="topics" aria-label="原文的全部定理"><option value="">按原文定理定位</option></select></nav>
<div class="panel"><aside id="list" aria-label="结果"></aside>
<article id="record" aria-live="polite"></article></div>
<footer>原稿版本 644fb7a · 本次审校逐段标注原文与定理的对应关系。Lean 检查形式陈述及其证明。标为修订的五处请结合原文和修订说明阅读。实测数据和文献引用有独立的证据边界。点击定理名可查看实际类型和证明。引用关系显示有源码位置的项目内直接引用。完整的逻辑依赖另由内核重放程序检查。</footer>
</main>
<dialog id="navdecl" aria-label="Lean 定义与证明">
<div class="tools" id="navigation">
<button id="back">上一级</button>
<input id="lookup" type="search" placeholder="搜索 Lean 定义、定理或模块" aria-label="搜索项目声明">
<button id="home">回到入口</button><button id="close">关闭</button></div>
<div id="detail"></div></dialog>
<script type="application/json" id="data">%%DATA%%</script>

<script>
"use strict";
const $ = id => document.getElementById(id);
const {entries, lean, sources, labels, anchors, modules, symbols} = JSON.parse($("data").textContent);
const mk = (tag, text, cls="") => {
  const e=document.createElement(tag);
  if (text!==null) e.textContent=text;
  if(cls) e.className=cls;
  return e;
};
const panel=$("navdecl"), detail=$("detail"), trail=[];
const entryTitle = {"thm":"定理","def":"定义","type":"类型"};
const excerpt=(mod,a,b)=>modules[mod][1].slice(a-1,b).join("\n");
function link(name,reset=false,text=name) {
  const b=mk("button",text,"node");
  b.onclick=()=>{ if(reset) trail.length=0; node(name); };
  return b;
}
function links(ids,title){
  if(ids.length===0)return;
  const row=mk("div",null,"connections");
  for(const id of ids)row.append(link(symbols[id]));
  detail.append(mk("h3",title+" · "+ids.length),row);
}
function node(name,add=true){
  if(add)trail.push(name);
  $("lookup").value="";
  if(!panel.open)panel.showModal();
  $("back").disabled=trail.length<2;
  $("home").disabled=trail.length<2;
  const [mod,a,b,kind,ty,base,body]=lean[name];
  detail.replaceChildren(mk("h2",name),mk("small",entryTitle[kind]+" · "+modules[mod][0]+" · "+a+"–"+b));
  if(ty)detail.append(mk("h3","Lean 输出的类型"),mk("pre",ty));
  links(base,"类型中的项目声明");
  links(body,"证明或定义体中的其他项目声明");
  detail.append(mk("h3","Lean 源码"),mk("pre",excerpt(mod,a,b),"dark"));
  panel.scrollTop=0;
}
$("back").onclick=()=>{
  if(!$("lookup").value && trail.length>1)trail.pop();
  node(trail[trail.length-1],false);
};
$("home").onclick=()=>{trail.length=1;node(trail[0],false);};
$("close").onclick=()=>panel.close();
$("lookup").oninput=()=>{
  const q=$("lookup").value.trim().toLowerCase();
  if(!q){node(trail[trail.length-1],false);return;}
  $("back").disabled=false;
  $("home").disabled=false;
  const found=symbols.filter(n=>n.toLowerCase().includes(q) || lean[n][0].toLowerCase().includes(q));
  detail.replaceChildren(mk("h3","找到 "+found.length+" 个项目声明"+(found.length>100?"，显示前 100 个。":"")));
  const row=mk("div",null,"connections");
  for(const n of found.slice(0,100))row.append(link(n));
  detail.append(row);
  panel.scrollTop=0;
};
for(const [src,a,b,title] of anchors){
  $("topics").add(new Option(title+" · "+src+" "+a,src+"-"+a));
}
$("topics").onchange=()=>{if($("topics").value)go($("topics").value);};
const warnings={
  "main-285": "区分 H/2 的逐步求和上界和 1 − 2⁻ᴴ 的精确保留分布误差。两者对同一批样本是否越过 0.1 可以给出不同答案。",
  "main-331": "对空掩码和单点掩码求和并控制剩余权重时，输入记录给出 0.633707 至 0.633715，舍入到三位为 0.634。原文 0.635 为抽样估计。",
  "main-401": "S8 的全连接模型取偶数 n。若 d ≥ b log n 且 b > 100，均匀采样的平均 TV 趋零当且仅当 nγ → ∞。γ = 1/n 给出正下界。即使 γ = log n/n，向上取整的 0.1 log n 与 200 log n 仍分别给出极限 1 和 0。",
  "main-403": "固定逆多项式精度和访问模型。若每个多项式采样器在所有充分大的规模上都失败，才可推出有效噪声率的最终上界。若只要求无穷多次失败，至多得到相应的子序列结论。",
  "SM-2753": "表中最后一列适用于偶数边长。奇数边长的结果不同。",
  "SM-2809": "仅越过块边界不保证穿越全部壳层，实际证明使用两个充分分离的端点。",
  "SM-2932": "第一个区间的线性宽度也随尺度变化。修正后的下界足以吸收这一项。"
};
const mark = r => mk("span",labels[r.status],"mark "+r.status);
const idOf = r => r.source+"-"+r.start;
const file = r => r.source+".tex · "+r.start+(r.end===r.start?"":"–"+r.end);
const source = r => sources[r.source].slice(r.start-1,r.end);
const search = entries.map(r=>[r.section,r.title,r.names.join(" "),r.note,...source(r)].join("\n").toLowerCase());
let visible=[],active=null;
for (const t of new Set(entries.map(r=>r.section))) $("section").add(new Option(t,t));
for (const [k,v] of Object.entries(labels)) {
  const count=entries.filter(r=>r.status===k).length;
  $("status").add(new Option(v+" · "+count,k));
}
function show(i,scroll=true) {
  const r=visible[i], box=$("record");
  box.replaceChildren();
  if(active!==null && $("list").children[active]) $("list").children[active].classList.remove("selected");
  active=i;
  if(!r){box.textContent="没有符合条件的条目，请调整筛选。";return;}
  const hit=$("list").children[i];
  hit.classList.add("selected");
  if(scroll)$("list").scrollTop=hit.offsetTop-$("list").firstElementChild.offsetTop;
  try{history.replaceState(null,"","#"+idOf(r));}catch(e){}
  const tools=mk("div",null,"tools");
  tools.append(mark(r),mk("small",r.section+" · "+file(r)));
  for(const [s,j] of [["上一条",i-1],["下一条",i+1]]){
    const b=mk("button",s);b.disabled=!visible[j];b.onclick=()=>show(j);tools.append(b);
  }
  tools.append(mk("span",(i+1)+" / "+visible.length));
  box.append(tools,mk("h2",r.title));
  $("topics").value="";
  if(warnings[idOf(r)])box.append(mk("p",warnings[idOf(r)],"notice"));
  for(const [src,a,b,title,proofs] of anchors){
    if(src!==r.source || b<r.start || a>r.end)continue;
    $("topics").value=src+"-"+a;
    const wrap=mk("div",null,"anchor"), links=mk("div",null,"connections");
    wrap.append(mk("h3",title+" · "+src+" "+a+"–"+b));
    for(const n of proofs)links.append(link(n,true));
    wrap.append(links);
    if(r.start>a || r.end<b){
      const full=mk("details",null);
      full.append(mk("summary","完整定理原文"),mk("pre",sources[src].slice(a-1,b).join("\n")));
      wrap.append(full);
    }
    box.append(wrap);
  }
  box.append(mk("p",r.note),mk("h3","原文 · "+file(r)),
             mk("pre",source(r).map((line,k)=>(r.start+k)+"  "+line).join("\n")));
  if(r.names.length)box.append(mk("h3","对应定理 · "+r.names.length));
  for(const name of r.names){
    const [mod,lo,hi,kind,type]=lean[name];
    const d=mk("details",null),source=modules[mod][0];
    d.append(mk("summary",name),mk("small",source+" · "+lo+"–"+hi),mk("br",null),
             link(name,true,"查看引用的定义与证明"));
    if(type)d.append(mk("h3","Lean 输出的类型"),mk("pre",type));
    d.append(mk("h3","Lean 源码"),mk("pre",excerpt(mod,lo,hi)));box.append(d);
  }
  box.scrollTop=0;
}
function apply(target) {
  const q=$("query").value.trim().toLowerCase(), s=$("section").value, k=$("status").value;
  const line=q.match(/^(main|sm)(?:\.tex)?[\s#:-]*(\d+)$/);
  visible=entries.filter((r,i)=>(!s||r.section===s)&&(!k||k===r.status)&&
    (line ? r.source.toLowerCase()===line[1] && r.start<=+line[2] && +line[2]<=r.end : search[i].includes(q)));
  active=null;
  $("list").replaceChildren(...visible.map((r,i)=>{
    const b=mk("button",null);
    b.append(mark(r),mk("small","  "+file(r)),mk("div",r.title));b.onclick=()=>show(i,false);return b;
  }));
  show(Math.max(0,visible.findIndex(r=>idOf(r)===target)));
}
function go(target) {
  $("query").value=""; $("section").value=""; $("status").value="";
  const [f,l]=target.split("-");
  const r=entries.find(row=>row.source===f && row.start<=+l && +l<=row.end);
  apply(r?idOf(r):"main-233");
}
for(const [t,key] of [["主定理","main-233"],["固定精度","SM-142"],["位复杂度","SM-112"],["反例","main-401"],
    ["固定损失数","main-353"],["一般信道","main-367"],["全局观测量","main-378"],["全连接模型","SM-2264"],
    ["实验","SM-2415"],["资源估算","SM-2757"],["深度 550","SM-2805"]]){
  const b=mk("button",t);b.onclick=()=>go(key);document.querySelector("nav").append(b);
}
$("clear").onclick=()=>go("");
for(const k of ["query","section","status"]) $(k).oninput=()=>apply();
window.onhashchange=()=>go(location.hash.slice(1));
go(location.hash.slice(1));
</script>
</body></html>
"""


if __name__ == "__main__":
    main()
