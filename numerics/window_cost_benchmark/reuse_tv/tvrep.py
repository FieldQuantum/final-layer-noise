"""Independent, paired d=4 Haar TV replication by circuit, with per-circuit commits."""
from pathlib import Path
import sys, json, os, time
import torch
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from readout_supplement import square_tv as sq
from types import SimpleNamespace

GAMMAS = [.1, .2, .25, .30, .35, .40, .45, .50]


def work(node, gpu):
    # Keep the circuits disjoint from c=0..19 used in the preceding experiment.
    rank = 0 if node == 'tx1' else 1
    if gpu < 4:
        return [(12,c,16,1) for c in range(20+4*rank+gpu,84,8)]
    if gpu < 6:
        return [(11,c,32,4) for c in range(20+2*rank+gpu-4,100,4)]
    if not rank:
        return [(L,c,128,{9:32,8:96,7:128}.get(L,256)) for L in [4,5,6,7,8,9] for c in range(20,60)]
    return [(10,c,128,16) for c in range(20,60)]


@torch.inference_mode()
def main(node,gpu):
    torch.set_num_threads(1)
    dev=torch.device("cuda:0")
    torch.cuda.set_per_process_memory_fraction(.52,dev)
    print(node,gpu,torch.cuda.get_device_name(0),torch.__version__,sq.np.__version__,flush=True)
    args=SimpleNamespace(out=Path("results/tv"))
    args.out.mkdir(parents=True,exist_ok=True)
    sq.validate(dev)
    old=None
    for L,c,shots,batch in work(node,gpu):
        if old!=L:
            torch.cuda.empty_cache()
        old=L
        # Zero loss is not evaluated here. Only the eight Bernoulli masks.
        sq.circuit(args,dev,L,c,batch,shots,[],GAMMAS)
    print("done",node,gpu,flush=True)


if __name__=="__main__":
    main(sys.argv[1],int(sys.argv[2]))
