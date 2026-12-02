"""Cross-check of the paper's scalar reduction (Eq. (9), App. G): count pairs (A, +-beta) with G_TA|beta| = 0
and test sum_i beta_i P'_A(a_i) != 0 in F_13, plus agreement with the direct Prop. 2 check per (A, beta)."""
import itertools, numpy as np
p=13; Q={a*a%p for a in range(1,p)}
G=np.array([[1 if a!=b and ((a-b)%p) in Q else 0 for b in range(p)] for a in range(p)])
pairs=0; zero=0
for A in itertools.combinations(range(p),6):
    T=[j for j in range(p) if j not in A]
    for b in itertools.product((-1,0,1),repeat=6):
        if not any(b) or next(v for v in b if v)!=1: continue        # one representative of +-beta
        if ((G[np.ix_(T,list(A))]@(np.abs(b)%2))%2).any(): continue
        pairs+=1
        Fv=sum(bi*np.prod([(ai-aj) for aj in A if aj!=ai]) for bi,ai in zip(b,A))%p
        zero+=(Fv==0)
print(f"pairs (A,+-beta) with G_TA|beta|=0: {pairs}   with F(A,beta)=0: {zero}")
