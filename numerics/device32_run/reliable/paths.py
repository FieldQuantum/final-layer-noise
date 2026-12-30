"""Reusable explicit contraction trees, from sweeps and multi-start TN searches."""
import concurrent.futures as cf
from pathlib import Path
import hashlib,json,os,sys,time,gzip,traceback,random
import cotengra,engine,analytic
HERE=Path(__file__).resolve().parent
cfg=json.loads((HERE/'config.json').read_bytes())
assert hashlib.sha256(Path(engine.__file__).read_bytes()).hexdigest()==cfg['engine']
assert cotengra.__version__=='0.8.4'
G=cfg['gammas']
SIG=hashlib.sha256(b''.join((HERE/f).read_bytes() for f in ('paths.py','config.json','analytic.py'))).hexdigest()
def emit(file,x):
    tmp=file.with_suffix('.pending'+str(os.getpid()))
    data=json.dumps(x,allow_nan=False,separators=(',',':')).encode()
    if file.suffix=='.gz':data=gzip.compress(data,compresslevel=2,mtime=0)
    tmp.write_bytes(data)
    tmp.replace(file)
def get(file):
    return json.loads(gzip.decompress(file.read_bytes()) if file.suffix=='.gz' else file.read_bytes())
def setup(k):
    j=cfg['jobs'][k]
    layers=cfg['layouts'][str(j['n'])]['layers']
    fixed=j['fixed'];t=j['targets']
    return layers,fixed,t,engine._cone(layers,fixed,t)
def sequential(a,t):
    # Ket and bra follow circuit time, with target operators before joining.
    n=2*a+t
    seq=[]
    def join(x,y):
        seq.append((x,y))
        return n+len(seq)-1
    u,v=0,1
    for i in range(1,a):
        u=join(u,2*i)
        v=join(v,2*i+1)
    for i in range(t): u=join(u,2*a+i)
    join(u,v)
    return seq

def lift(tr, net, a, t):
    # Expand each folded gate into ket and bra siblings on the explicit graph.
    ssa=[]; d={}; g=0; n=2*a+t
    for j,(kind,spec) in enumerate(net[3]):
        if kind=='ket':
            d[j]=n+len(ssa)
            ssa.append((2*g,2*g+1));g+=1
        elif j in net[2]:
            d[j]=2*a+net[2].index(j)
        else:d[j]=None
    assert g==a
    for idx,(u,v) in enumerate(tr.get_ssa_path(),start=tr.N):
        x,y=d.pop(u),d.pop(v)
        if x is not None and y is not None:
            d[idx]=n+len(ssa);ssa.append((x,y))
        else:d[idx]=y if x is None else x
    assert len(ssa)==n-1
    return ssa

def assess(ssa,layers,fixed,t,source,**kw):
    terms=analytic.compile_terms(layers,fixed,t,ssa)
    v=analytic.direct_cost(terms,len(t),0,0)
    curve=[analytic.mean_cost(terms,len(t),g) for g in G]
    assert abs(curve[0]/v-1)<1e-12
    return dict(source=source,ssa=ssa,cost=v,curve=curve,peak0=max(M for M,_,_,_,_ in terms),
        peak_bound=max(M<<a.bit_count() for M,_,_,a,_ in terms),
        path_hash=hashlib.sha256(json.dumps(ssa,separators=(',',':')).encode()).hexdigest(),**kw)

def search(arg):
    k,b=arg
    file=HERE/'bank'/f'{k}_{b:02d}.json.gz'
    if file.exists():
        cached=get(file)
        assert (cached['sig'],cached['k'],cached['b'])==(SIG,k,b)
        return k,b,0
    start=time.monotonic()
    layers,fixed,t,cone=setup(k)
    seed=(cfg['jobs'][k]['seed']+b)%(1<<32)
    f=set(fixed)
    if b%6==4:
        f=set(random.Random(seed).sample(fixed,len(fixed)//2))
    if b%6==5:f=set()
    res=[]
    if b==0:
        res.append(assess(sequential(len(cone[0]),len(t)),layers,fixed,t,'time_sweep'))
    for i,rep in enumerate(engine.REPS):
        net=engine._network(cone,f,t,rep,describe=True)
        for obj,mod,off in engine.OBJECTIVES:
            s=(seed+1009*i+off)%(1<<32)
            tr=engine._tree(net,24,s,obj,mod)
            ssa=tr.get_ssa_path() if i==0 else lift(tr,net,len(cone[0]),len(t))
            r=assess(ssa,layers,fixed,t,rep,seed=s,obj=obj)
            if i==0:
                extra=sum(1<<z for z,x in enumerate(fixed) if x not in f)
                v=analytic.direct_cost(analytic.compile_terms(layers,fixed,t,ssa),len(t),extra,0)
                assert v==engine._tally(tr,net[2])['flops']
            res.append(r)
    elapsed=time.monotonic()-start
    emit(file,dict(k=k,sig=SIG,b=b,guide=sorted(f),seed=seed,sec=elapsed,plans=res))
    return k,b,round(elapsed,3)

def poolrun(fn,jobs,workers):
    errors=[]
    with cf.ProcessPoolExecutor(max_workers=workers) as pool:
        tasks={pool.submit(fn,j):j for j in jobs}
        for idx,f in enumerate(cf.as_completed(tasks),1):
            try:print(idx,*f.result(),flush=True)
            except Exception:
                traceback.print_exc(); errors.append(tasks[f])
    print('completed',len(jobs),'errors',errors,flush=True)
    if errors:raise SystemExit(1)

if __name__=='__main__':
    host,workers=sys.argv[1:3]
    (HERE/'bank').mkdir(exist_ok=True)
    keys=[k for k,j in cfg['jobs'].items() if j['host']==host]
    args=sorted([(k,b) for k in keys for b in range(cfg['banks'])],
        key=lambda x:(-cfg['jobs'][x[0]]['n'],x[1],x[0]))
    print(host,len(args),workers,SIG,time.time(),sys.version,flush=True)
    poolrun(search,args,int(workers))
