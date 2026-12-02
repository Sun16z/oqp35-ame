# Exact certificate for CWS-diagonal states rho = sum_c p_c Z^c|G><G|Z^c on a fixed 13-vertex graph G:
# rho is 6-uniform iff Walsh(p)(x) = 0 for every nonzero x whose stabilizer element g_x has weight <= 6,
# and rank(rho) = |supp p|. Dual certificate: f(c) = y0 + sum_u y_u (-1)^{u.c} >= [c==0] for all c
# implies p_c <= y0 for every feasible p, hence rank >= ceil(1/y0). Checked in exact integers.
import numpy as np, json, sys, math
from fractions import Fraction as Fr
from scipy.optimize import linprog
N=13; DIM=1<<N
ADJ=[378, 2441, 4744, 1191, 3169, 3609, 657, 1358, 5763, 6500, 4536, 4658, 3844]   # D5_ADJ_ROWS
pc=lambda v: bin(v).count("1")
Amat=[[(ADJ[i]>>j)&1 for j in range(N)] for i in range(N)]
assert all(Amat[i][i]==0 and all(Amat[i][j]==Amat[j][i] for j in range(N)) for i in range(N))
def z_of(x):
    z=0
    for i in range(N):
        if (x>>i)&1: z^=ADJ[i]
    return z
U=[x for x in range(1,DIM) if pc(x|z_of(x))<=6]
chi=np.array([[1 if pc(u&c)%2==0 else -1 for c in range(DIM)] for u in U],dtype=np.int64)
m=len(U)
A_ub=-np.hstack([np.ones((DIM,1)),chi.T.astype(float)]); b_ub=-np.eye(1,DIM,0).ravel()
r=linprog(np.r_[1.0,np.zeros(m)],A_ub=A_ub,b_ub=b_ub,bounds=[(None,None)]*(m+1),method="highs")
Dn=10**7
yi=[int(round(v*Dn)) for v in r.x[1:]]
f=(chi.T.astype(object)@np.array(yi,dtype=object))          # exact integers, = Dn * sum_u y_u chi_u(c)
need=max((Dn if c==0 else 0)-int(f[c]) for c in range(DIM))
y0=Fr(need,Dn)
ok=all(need+int(f[c]) >= (Dn if c==0 else 0) for c in range(DIM))
bound=math.ceil(1/y0)
print(f"|U<=6|={m}  LP y0={r.fun:.10f}  exact y0={y0} ({float(y0):.7f})  certificate_valid={ok}  =>  rank >= {bound}")
json.dump(dict(graph_adj_rows=ADJ,U_le6=U,denominator=Dn,y0=[y0.numerator,y0.denominator],y_times_denominator=yi,valid=ok,rank_lower_bound=bound),
          open(sys.argv[1],"w"))
