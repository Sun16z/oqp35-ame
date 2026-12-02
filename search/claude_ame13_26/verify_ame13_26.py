"""
Independent exact check of Pandya's AME(13,26) state (arXiv:2612.00509v1, Sec. IV.4, Eq. (5),(8)).

State: psi(x,y) = 26^{-13/2} (-1)^{f_G(x)} w^{x^T B y + f_C(y)},  x in {0,1}^13, y in F_13^13, w = e^{2 pi i/13}.

Derivation used here (re-derived, not copied): for a cut A (|A| = 6) with traced set T,
an entry of rho_A between (x_A,y_A) and (x'_A,y'_A), beta = x_A - x'_A in {0,+-1}^A, delta = y_A - y'_A, equals
(up to a nonzero constant phase)  13^7 * [C_TA delta + (B_AT)^T beta == 0]  *  prod_{j in T} (1 + (-1)^{sigma_j} w^{c_j}),
sigma = G_TA (beta mod 2) mod 2,  c = B_TA delta.  So rho_A = I/26^6 iff
 (i)  C_TA has full column rank (beta = 0 forces delta = 0), and
 (ii) for every nonzero beta whose equation is soluble, some j in T has sigma_j = 1 and c_j = 0.
Checking all |A| = 6 cuts suffices (smaller marginals are partial traces).
"""
import itertools, sys
import numpy as np
p=13; N=13; F=range(p)
inv=[0]+[pow(a,p-2,p) for a in range(1,p)]
Q={a*a%p for a in range(1,p)}; NQ=[a for a in F if a not in Q]
assert sorted(Q)==[1,3,4,9,10,12]
G=np.array([[1 if a!=b and ((a-b)%p) in Q else 0 for b in F] for a in F])
assert (G==G.T).all()
C=np.zeros((p,p),dtype=np.int64)
for a in Q:
    for b in NQ:
        C[a,b]=C[b,a]=inv[(a-b)%p]
B=np.zeros((p,p),dtype=np.int64)           # B[a,b]: row a (binary digit x_a), column b (13-level digit y_b)
for b in NQ:
    for a in F:
        if a==b: continue
        if a in Q:   B[a,b]=3*b*inv[((a-b)**2)%p]%p
        elif a!=0:   B[a,b]=9*inv[(a-b)%p]%p
        else:        B[a,b]=8*inv[(0-b)%p]%p
assert (B[:,sorted(Q)]==0).all() and (np.diag(B)==0).all()

def solve_mod(M,rhs):
    """M: (m,n) full column rank over F_p, rhs: (m,K). Returns (delta (n,K), consistent mask (K,)) via elimination."""
    m,n=M.shape; A=np.concatenate([M%p,rhs%p],axis=1).astype(np.int64); r=0; piv=[]
    for col in range(n):
        rows=[i for i in range(r,m) if A[i,col]%p]
        if not rows: return None,None
        i=rows[0]; A[[r,i]]=A[[i,r]]
        A[r]=A[r]*inv[A[r,col]]%p
        for i2 in range(m):
            if i2!=r and A[i2,col]: A[i2]=(A[i2]-A[i2,col]*A[r])%p
        piv.append(col); r+=1
    delta=A[:n,n:]; consistent=(A[n:,n:]%p==0).all(axis=0)
    return delta,consistent

betas=np.array([b for b in itertools.product((-1,0,1),repeat=6) if any(b)],dtype=np.int64).T   # (6,728)
n_cuts=n_cond=n_soluble=n_bad=0; rank_fail=0
for A in itertools.combinations(range(N),6):
    T=[j for j in range(N) if j not in A]; A=list(A)
    CTA=C[np.ix_(T,A)]; BAT=B[np.ix_(A,T)]; BTA=B[np.ix_(T,A)]; GTA=G[np.ix_(T,A)]
    rhs=(-(BAT.T@betas))%p                                  # (7,728)
    delta,ok=solve_mod(CTA,rhs)
    n_cuts+=1; n_cond+=betas.shape[1]
    if delta is None: rank_fail+=1; continue
    sigma=(GTA@(np.abs(betas)%2))%2                          # (7,728)
    c=(BTA@delta)%p                                          # (7,728)
    vanish=((sigma==1)&(c==0)).any(axis=0)
    bad=ok&~vanish
    n_soluble+=int(ok.sum()); n_bad+=int(bad.sum())
    if bad.any():
        k=int(np.argmax(bad)); print("VIOLATION cut",A,"beta",betas[:,k].tolist()); 
print(f"cuts={n_cuts}  full-column-rank failures={rank_fail}  signed conditions={n_cond}  soluble={n_soluble}  violations={n_bad}")
print("AME(13,26) verified" if rank_fail==0 and n_bad==0 else "NOT verified")
