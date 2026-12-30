"""Per-row exact policy and adaptively selected path estimates."""
from paths import HERE,cfg,setup,get,emit,poolrun,analytic,G,SIG
import adaptive,hashlib,time,math,sys,json
VERSION=hashlib.sha256(SIG.encode()+(HERE/'adaptive.py').read_bytes()+(HERE/'integration.py').read_bytes()).hexdigest()
def banks(k):
    for b in range(cfg['banks']):
        data=get(HERE/'bank'/f'{k}_{b:02d}.json.gz')
        assert (data['sig'],data['k'],data['b'])==(SIG,k,b)
        assert len(data['plans'])==4+(b==0)
        for plan in data['plans']:
            yield b,plan

def compile_pool(k,records):
    layers,fixed,t,cone=setup(k)
    H,T=len(fixed),len(t)
    candidates=[]
    terms=[]
    unique=set()
    for b,r in records:
        digest=hashlib.sha256(json.dumps(r['ssa'],separators=(',',':')).encode()).hexdigest()
        assert digest==r['path_hash']
        coeff=analytic.compile_terms(layers,fixed,t,r['ssa'])
        assert analytic.direct_cost(coeff,T,0,0)==r['cost']
        # All history traces, all targets retained gives an upper bound.
        # For any nonempty target set, each node is visited at least once.
        upper=analytic.direct_cost(coeff,T,(1<<H)-1,0)
        lower=sum(M*(8*K-2) for M,K,mask,a,d in coeff)
        assert 0<lower<=r['cost']<=upper
        terms.append(coeff)
        candidates.append(dict(bank=b,**{a:v for a,v in r.items() if a!='ssa'},lower=lower,upper=upper))
    cap=min(a['upper'] for a in candidates)
    live=[]
    for i,r in enumerate(candidates):
        if r['lower']>cap or r['path_hash'] in unique:continue
        unique.add(r['path_hash']);live.append(i)
    assert live
    return H,T,candidates,live,[terms[i] for i in live]

def integrate(k,records,draws):
    H,T,cs,live,terms=compile_pool(k,records)
    reps=[]
    for counter in [0,1]:
        seed=int(hashlib.sha256(f'{k}/masks-v2/{counter}'.encode()).hexdigest()[:16],16)
        a=adaptive.integrate(terms,H,T,G,seed,draws=draws)
        reps.append(a)
        for j,p in enumerate(a['points']):
            assert math.isclose(p['fixed_upper'],min(c['curve'][j] for c in cs),rel_tol=2e-12)
            for i,expected in zip(live,p['fixed_means']):
                assert math.isclose(expected,cs[i]['curve'][j],rel_tol=2e-12)
        assert all(s['method']=='enumerated' for s in a['strata'] if s['k']<=2)
        if all(s['exact'] for s in a['strata']):break
    return dict(k=k,version=VERSION,bank_sig=SIG,candidates=cs,live=live,reps=reps)

def run(k):
    t=time.monotonic()
    out=HERE/'rows'/(k+'.json.gz')
    if out.exists():
        assert get(out)['version']==VERSION
        return k,'cached'
    res=integrate(k,banks(k),512)
    res['sec']=time.monotonic()-t
    emit(out,res)
    return k,len(res['live']),len(res['reps']),round(res['sec'],3)

if __name__=='__main__':
    host,workers=sys.argv[1:3]
    (HERE/'rows').mkdir(exist_ok=True)
    keys=[k for k,j in cfg['jobs'].items() if j['host']==host]
    print(host,len(keys),VERSION,time.time(),flush=True)
    deadline=time.monotonic()+3*3600
    while not (HERE/'paths.rc').exists() or not (HERE/'paths.rc').read_text().strip():
        if time.monotonic()>deadline:raise SystemExit('path bank deadline')
        time.sleep(3)
    assert (HERE/'paths.rc').read_text().strip()=='0'
    print('integrating',time.time(),flush=True)
    poolrun(run,sorted(keys,reverse=True),min(int(workers),len(keys)))
