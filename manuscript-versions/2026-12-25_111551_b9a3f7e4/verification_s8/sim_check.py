import numpy as np, itertools as it, time, json, sys
from multiprocessing import Pool

def draw4(rng):
    z = rng.standard_normal((4,4)) + 1j*rng.standard_normal((4,4))
    q,r = np.linalg.qr(z / np.sqrt(2.))
    # Global phases have no effect on the observable
    return q*np.sign(r.diagonal().real)
def on2(z, i, j, g):
    s=np.moveaxis(z,(i,j),(0,1))
    return np.moveaxis((g @ s.reshape(4,-1)).reshape(s.shape),(0,1),(i,j))

def state(rng):
    ket0 = np.array([1., 0.])
    hh=[np.kron(np.kron(draw4(rng)[:,0],draw4(rng)[:,0]),ket0).reshape((2,)*5) for _ in range(4)]
    for a in range(4):
        for x in (1,3):
            hh[a]=on2(hh[a],x,x+1,draw4(rng))
    pairs=[]
    for a in (0,2):
        v=np.multiply.outer(hh[a],hh[a+1])
        for x in range(5):
            v=on2(v,x,x+5,draw4(rng))
        pairs.append(v)
    z=np.multiply.outer(*pairs)
    for x in range(5):
        z=on2(z,5+x,10+x,draw4(rng))
    # Collapse last two layers into one row unitary
    u=[np.kron(np.kron(draw4(rng),draw4(rng)),np.eye(2)) for r in range(4)]
    v=[np.kron(np.eye(2),np.kron(draw4(rng),draw4(rng))) for r in range(4)]
    for a in range(4):
        z=(z.reshape(-1,32) @ (v[3-a] @ u[3-a]).T).T.copy()
    return z.reshape(1024,512,2)

def testseed(seed):
    z=state(np.random.default_rng(seed))
    p=np.abs(z)**2
    assert abs(p.sum()-1)<1e-11
    b=p.sum(axis=0)
    # Direct determinant evaluation instead of subtracting conditional probabilities.
    weighted=((p[:,:,1]*b[:,0]-p[:,:,0]*b[:,1])/b.sum(1)).reshape((2,)*10+(512,))
    assert np.abs(weighted.sum(tuple(range(10)))).max()<1e-12
    order=[0,1,5,6,2,3,4,7,8,9,10]
    table=weighted.transpose(order).reshape(2,2,2,2,-1)
    return [np.mean([np.abs(table.sum(axis=drop)).sum() for drop in it.combinations(range(4),t)]) for t in [0,1,2,4]]
if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 512;start=time.time()
    with Pool(4) as pool:
        vals=list(pool.imap(testseed,range(6100000,6100000+n),chunksize=3))
    arr=np.array(vals); mu=arr.mean(0); sem=arr.std(0,ddof=1)/np.sqrt(n)
    print(n,time.time()-start,mu,sem, (mu[0]-mu[1])/(mu[0]-mu[3]))
    j=json.load(open('numerics/results/exp7b_single_site_512c.json'))
    ref = [j[s] for s in ['E_norm_h','E_norm_single','E_norm_2_in_V','E_norm_TV_full_block']]
    ref_se = [j[s] for s in ['E_norm_h_se','E_norm_single_se','E_norm_2_in_V_se','E_norm_TV_se']]
    if n == j["n_circuits"]:
        print("Max discrepancies in means and standard errors", max(abs(mu-ref)), max(abs(sem-ref_se)))
        np.testing.assert_allclose(mu, ref, atol=1e-12, rtol=0)
        np.testing.assert_allclose(sem, ref_se, atol=1e-12, rtol=0)
