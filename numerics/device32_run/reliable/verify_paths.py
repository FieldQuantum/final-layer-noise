"""Replay every guide class on the 32-cycle 8-qubit device subgraph."""
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import numpy as np, cotengra as ctg, engine, replay
from test_engine import reference
import paths,analytic,test_analytic,test_adaptive
def test():
    rng=np.random.default_rng(7426)
    worst=0.; checks=0; count=0
    for k in ['n08r00w00','n08r02w01','n08r03w03']:
        layers,fixed,t,cone=paths.setup(k)
        gates=[[np.linalg.qr(rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)))[0].reshape((2,)*4)
                for _ in row] for row in layers]
        bits=rng.integers(2,size=8).tolist()
        guides=[paths.sequential(len(cone[0]),len(t))]
        for rep in engine.REPS:
            for f in [fixed, fixed[::2], []]:
                net=engine._network(cone,f,t,rep,True)
                tr=engine._tree(net,2,171,'size',(.6,2.5))
                guides.append(tr.get_ssa_path() if rep=='explicit_gate' else paths.lift(tr,net,len(cone[0]),len(t)))
        for ssa in guides:
            count+=1
            terms=analytic.compile_terms(layers,fixed,t,ssa)
            H,T=len(fixed),len(t)
            for e,m in [(0,0),((1<<H)-1,0),((1<<H)//3,(1<<T)//3),((1<<H)//2,(1<<T)-2)]:
                h=[q for j,q in enumerate(fixed) if not (e>>j&1)]
                targets=[q for j,q in enumerate(t) if not (m>>j&1)]
                ix,dim,pr,spec=engine._network(cone,h,t,'explicit_gate',True)
                pos=[u for j,u in enumerate(pr) if not (m>>j&1)]
                tree=ctg.ContractionTree.from_path(ix,(),dim,ssa_path=ssa,check=True)
                a=replay._arrays(layers,gates,spec,bits,'explicit_gate')
                val,observed=replay._compile(tree,(ix,dim,pos,spec),a,targets,bits,'cpu')()
                ref=reference(8,layers,gates,h,targets,bits)
                np.testing.assert_allclose(val.numpy(),ref,rtol=2e-12,atol=2e-14)
                assert observed==analytic.direct_cost(terms,T,e,m)
                worst=max(worst,float(np.max(abs(ref-val.numpy())))); checks+=1
    return dict(trees=count, numeric_replays=checks,max_abs_error=worst)
if __name__=='__main__':
    q=dict(analytic=test_analytic.check(),adaptive=test_adaptive.check(),guides=test())
    print(json.dumps(q))
    paths.emit(paths.HERE/'tests.json',q)
