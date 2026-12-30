"""Cross-check an order-flexible exact ideal sampler with independent dense Born contractions."""
from pathlib import Path
import sys, json
import numpy as np
import torch

import idealtn
from readout_supplement.square_tv import square


@torch.inference_mode()
def main():
    dev=torch.device('cuda:0')
    torch.set_num_threads(1)
    torch.cuda.set_per_process_memory_fraction(0.5,dev)
    rng=np.random.default_rng(20261230)
    audit=idealtn.self_test()
    print('direct checks',audit,flush=True)
    full={}
    for L in range(4,13):
        errs=[]
        c=20+L
        prep=idealtn.prepare(L,c)
        ev=square(L,c,dev)
        for _ in range(3):
            terminal=[]
            bits=idealtn.sample(L,prep,rng,audit=lambda ids,p,y: terminal.append(float(p[y])))
            q=torch.as_tensor(bits.astype(np.int64).reshape(1,L,L),device=dev)
            state=ev.sigma_uncond[0].unsqueeze(0)
            for r in range(0,L,2):
                bot=q[:,r+1] if r+1<L else torch.full_like(q[:,0],2)
                mat=ev._apply_v0_batched(r,state,q[:,r],bot)
                if r+2<L:
                    state=ev._advance_to_next_even(r,mat)
            born=(mat*ev.R_tail[r]).sum().real.item()
            err=abs(np.log(born)-np.log(terminal[-1]))
            if not err<1e-9:
                raise ArithmeticError((L,err))
            errs.append(err)
        full[str(L)]=dict(**idealtn.ideal_cost(L),max_log_error=max(errs),test_circuit=c)
        print('L',L,full[str(L)],flush=True)
        del ev,state,q,mat
        torch.cuda.empty_cache()
    p=Path('results/idealtn.json')
    tmp=p.with_suffix('.part')
    tmp.write_text(json.dumps(dict(direct=audit,grids=full),indent=2))
    tmp.replace(p)


if __name__=="__main__":
    main()
