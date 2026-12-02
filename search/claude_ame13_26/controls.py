"""Controls for verify_ame13_26.py:
 (1) negative controls: corrupt the construction and confirm the checker reports violations;
 (2) brute-force validation of the derivation on small random instances of the same phase form
     (direct reduced density matrices vs. the predicted nonzero pattern)."""
import itertools, numpy as np, runpy, sys, io, contextlib
here=sys.argv[1]
def run_check(Gm,Cm,Bm,p,N,k):
    inv=[0]+[pow(a,p-2,p) for a in range(1,p)]
    betas=np.array([b for b in itertools.product((-1,0,1),repeat=k) if any(b)],dtype=np.int64).T
    bad=0; rankfail=0
    for A in itertools.combinations(range(N),k):
        T=[j for j in range(N) if j not in A]; A=list(A)
        M=Cm[np.ix_(T,A)]%p; rhs=(-(Bm[np.ix_(A,T)].T@betas))%p
        Aug=np.concatenate([M,rhs],1).astype(np.int64); r=0; m,n=M.shape; okrank=True
        for col in range(n):
            rows=[i for i in range(r,m) if Aug[i,col]%p]
            if not rows: okrank=False; break
            i=rows[0]; Aug[[r,i]]=Aug[[i,r]]; Aug[r]=Aug[r]*inv[Aug[r,col]]%p
            for i2 in range(m):
                if i2!=r and Aug[i2,col]: Aug[i2]=(Aug[i2]-Aug[i2,col]*Aug[r])%p
            r+=1
        if not okrank: rankfail+=1; continue
        delta=Aug[:n,n:]; ok=(Aug[n:,n:]%p==0).all(0)
        sigma=(Gm[np.ix_(T,A)]@(np.abs(betas)%2))%2; c=(Bm[np.ix_(T,A)]@delta)%p
        bad+=int((ok&~((sigma==1)&(c==0)).any(0)).sum())
    return rankfail,bad
# ---- (1) negative controls on the real construction
ns=runpy.run_path(here+"/verify_ame13_26.py",run_name="lib") if False else None
src=open(here+"/verify_ame13_26.py").read().split("def solve_mod")[0]
g={}; exec(src,g); G,C,B,p=g["G"],g["C"],g["B"],g["p"]
print("original              :",run_check(G,C,B,p,13,6))
rng=np.random.default_rng(1)
for t in range(3):
    B2=B.copy(); nz=np.argwhere(B2); i,j=nz[rng.integers(len(nz))]; B2[i,j]=(B2[i,j]+1+rng.integers(12))%p
    print(f"B entry ({i},{j}) changed:",run_check(G,C,B2,p,13,6))
G2=G.copy(); G2[0,1]^=1; G2[1,0]^=1
print("one Paley edge flipped:",run_check(G2,C,B,p,13,6))
print("B = 0                 :",run_check(G,C,np.zeros_like(B),p,13,6))
# ---- (2) brute-force validation of the derivation on small instances
def state(Gm,Cm,Bm,p,N):
    w=np.exp(2j*np.pi/p); psi=np.zeros((2,)*N+(p,)*N,dtype=complex)
    for x in itertools.product((0,1),repeat=N):
        sx=sum(Gm[i,j]*x[i]*x[j] for i in range(N) for j in range(i+1,N))%2
        xb=np.array(x)@Bm
        for y in itertools.product(range(p),repeat=N):
            e=(int(xb@np.array(y))+sum(Cm[i,j]*y[i]*y[j] for i in range(N) for j in range(i+1,N)))%p
            psi[x+y]=(-1)**sx*w**e
    return psi/np.linalg.norm(psi)
def is_ame_direct(psi,N,k,p):
    for A in itertools.combinations(range(N),k):
        axes=list(A)+[N+a for a in A]; rest=[i for i in range(2*N) if i not in axes]
        Mt=np.transpose(psi,axes+rest).reshape((2*p)**k if False else 2**k*p**k,-1)
        rho=Mt@Mt.conj().T
        if not np.allclose(rho,np.eye(len(rho))/len(rho),atol=1e-9): return False
    return True
agree=0; tot=0; seen={True:0,False:0}
for trial in range(60):
    N,k,p=(3,1,3) if trial%2 else (5,2,3)
    Gm=np.triu(rng.integers(0,2,(N,N)),1); Gm=Gm+Gm.T
    Cm=np.triu(rng.integers(0,p,(N,N)),1); Cm=Cm+Cm.T
    Bm=rng.integers(0,p,(N,N))*(rng.random((N,N))<0.7)
    psi=state(Gm,Cm,Bm,p,N)
    pred=run_check(Gm,Cm,Bm,p,N,k)==(0,0); act=is_ame_direct(psi,N,k,p)
    tot+=1; agree+=(pred==act); seen[act]+=1
print(f"small-instance agreement (formula vs direct rho_A): {agree}/{tot}  (actually AME: {seen[True]}, not AME: {seen[False]})")
