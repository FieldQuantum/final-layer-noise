"""Check the geometric widths and the transcription of Table S1, without timing a GPU."""
import json
from pathlib import Path
from collections import Counter

ROOT = Path(__file__).resolve().parents[2]


def read(name):
    return json.loads((ROOT / "numerics/results" / name).read_text(encoding="utf-8"))

def width(L,d,w,row):
    # Each wire points to its next tensor. Walk backwards through the light cone.
    # Gates are assigned to their leftmost column. Count both bra and ket.
    active={divmod(q,L):q%L for q in range((row-w)*L,row*L+L//2+1)}
    crossings=Counter()
    def add(a,b):
        for cut in range(min(a,b),max(a,b)):
            crossings[cut]+=2
    for t in reversed(range(d)):
        for r in range(L):
            for c in range(L):
                if t%4<2 and c%2==t%2 and c+1<L: other=(r,c+1)
                elif t%4>=2 and r%2==t%2 and r+1<L: other=(r+1,c)
                else: continue
                if (r,c) not in active and other not in active: continue
                for v in [(r,c),other]:
                    add(c,active.get(v,v[1]))
                    active[v]=c
    for (_,c),col in active.items(): add(c,col)
    return max(crossings.values(),default=0)


def printed_rows(block):
    """Read the geometry or timing rows, preserving empty cells."""
    rows = {}
    for text in block.splitlines():
        line = "".join(text.split())
        if not line.startswith("$("):
            continue
        if not line.endswith(r"\\"):
            raise ValueError(f"Incomplete row {text!r}")
        cells = line[:-2].split("&")
        if len(cells) != 5 or cells[0] in rows:
            raise ValueError(f"Invalid or duplicate row {text!r}")
        rows[cells[0]] = cells[1:]
    return rows


def check_table(tex, entries, records):
    table = tex.split(r"\label{tab:sm-cuts}", 1)[1].split(r"\end{table}", 1)[0]
    caption, geometry, timing = table.split(r"\begin{tabular}")
    observed = (printed_rows(geometry), printed_rows(timing))
    cuts, times = {}, {}
    for row in entries:
        key = row["depth"], row["w"], row["L"]
        if key in cuts:
            raise ValueError(f"Duplicate geometry {key}")
        cuts[key] = row["bulk_cut_bits"], row["last_row_cut_bits"]
    for row in records:
        if row["row_regime"] != "interior_bulk":
            continue
        key = row["depth"], row["w"], row["L"]
        if key in times:
            raise ValueError(f"Duplicate timing {key}")
        ms = row["site_gpu_time_ms"]
        if (ms is None) != (row["contraction_width_log2"] > 27):
            raise ValueError(f"Inconsistent benchmark width cap at {key}")
        times[key] = "" if ms is None else "$%.1f$" % ms

    expected_cuts, expected_times = {}, {}
    sizes = (6, 8, 10, 12, 16, 20)
    for d, w in ((4, 1), (4, 2), (4, 3), (6, 1), (6, 2), (8, 1)):
        key = "$(%d,%d)$" % (d, w)
        bulk, edge = [], []
        for L in sizes:
            b = max(width(L, d, w, r) for r in (L//2 - 1, L//2) if r >= w)
            e = width(L, d, w, L - 1)
            if (b, e) != cuts[d, w, L]:
                raise ValueError(f"Geometry mismatch at {(d, w, L)}")
            bulk.append(b)
            edge.append(e)
        if len(set(bulk[2:])) != 1 or len(set(edge)) != 1:
            raise ValueError(f"Cut widths disagree across even sizes for {key}")
        expected_cuts[key] = ["$%d$" % v for v in [*bulk[:3], edge[0]]]
        if d != 8:
            expected_times[key] = [times[d, w, L] for L in sizes[:4]]

    if observed != (expected_cuts, expected_times):
        raise ValueError(f"Table S1 differs from archive\n{observed}\n{expected_cuts, expected_times}")
    missing = [(k, i) for k, row in expected_times.items() for i, cell in enumerate(row) if not cell]
    if missing != [("$(6,2)$", 3)]:
        raise ValueError(f"Unexpected cells without a timing {missing}")
    x, y, z = (times[4, w, 16] for w in (1, 2, 3))
    statement = f"$d=4$ and $L=16$, we obtain {x}, {y} and {z} ms at $w=1,2,3$"
    if statement not in " ".join(caption.split()):
        raise ValueError("Table S1 caption times or ordering disagree with the archive")


def main():
    tex = (ROOT / "paper/SM.tex").read_text(encoding="utf-8")
    # The 3B geometry is unchanged. Timings in this revision come from 8A,
    # which already reports milliseconds per site for both bit values.
    check_table(tex, read("exp3b_col_sweep_cuts.json"), read("exp8a_runtime_v100.json")["records"])
    print("Table S1 passed for 72 cut widths, 19 timed cells, 1 blank and 3 caption times.")


if __name__ == "__main__":
    main()
