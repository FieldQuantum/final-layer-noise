"""Check the geometric widths and the transcription of Table S1, without timing a GPU."""
import json
from pathlib import Path
from collections import Counter

def read(name):
    return json.loads((Path("numerics/results") / name).read_text())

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

def main():
    entries=read("exp3b_col_sweep_cuts.json")
    keys=[(4,1),(4,2),(4,3),(6,1),(6,2),(8,1)]
    times=read("exp3b_tn_scaling.json")
    tex = (Path(__file__).resolve().parents[1] / 'SM.tex').read_text()
    table = tex.split(r'\label{tab:sm-cuts}', 1)[1].split(r'\end{table}', 1)[0]
    tokens = [''.join(t.split()) for t in table.splitlines()]
    n = nt = 0
    for d,w in keys:
        cuts = []
        for L in [6,8,10,12,16,20]:
            entry, = [e for e in entries if (e["depth"],e["w"],e["L"]) == (d,w,L)]
            bulk = max(width(L,d,w,t) for t in [L//2-1,L//2] if t>=w)
            edge = width(L,d,w,L-1)
            assert (bulk,edge) == (entry["bulk_cut_bits"],entry["last_row_cut_bits"])
            cuts.append((bulk,edge))
            n += 1
        assert len(set(cuts[2:])) == 1 and len({v[1] for v in cuts}) == 1
        def check_row(numbers):
            row = '$(%d,%d)$' % (d,w) + ''.join(f'&${v}$' for v in numbers)
            assert any(t.startswith(row) for t in tokens), row
        check_row([c[0] for c in cuts[:3]] + [cuts[0][1]])
        measured = {}
        for r in times:
            if (r["depth"],r["w"],r["row_regime"]) != (d,w,"interior_bulk"):
                continue
            if r["site_gpu_time_ms"] is not None:
                assert r["site_gpu_time_ms"] == 2*r["gpu_time_ms"]
                measured[r["L"]] = f'{r["site_gpu_time_ms"]:.1f}'
                nt += 1
        if measured:
            check_row([measured[L] for L in [6,8,10,12]])
        if 16 in measured:
            assert d == 4 and f'${measured[16]}$' in table.split(r'\footnotesize')[0]
        print("d,w",d,w,"cuts",cuts,"ms/site by L",measured)
    assert (n,nt) == (36,23)
    print(n, "geometries in both row regimes and", nt, "archived V100 estimates matched Table S1.")

if __name__ == '__main__':
    main()
