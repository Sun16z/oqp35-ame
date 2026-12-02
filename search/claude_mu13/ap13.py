# Alternating projections for a K-uniform N-qubit density matrix of rank <= R (resumable).
#   A = {rho : Tr(E rho) = 0 for all Paulis with 1 <= wt(E) <= K, Tr rho = 1}  (exact projection in the Pauli basis)
#   B = {PSD, rank <= R}  (top-R eigen-truncation; "equal" mode sets all R eigenvalues to 1/R)
# usage: ap13.py OUTPREFIX N K R SEED MAX_ITERS [equal]
import sys, os, time, json, numpy as np
out=sys.argv[1]; N=int(sys.argv[2]); K=int(sys.argv[3]); R=int(sys.argv[4]); seed=int(sys.argv[5]); iters=int(sys.argv[6])
EQ = len(sys.argv)>7 and sys.argv[7]=="equal"
D=1<<N; cdt=np.complex64 if N>=11 else np.complex128
def views(A,q):
    hi=1<<(N-1-q); lo=1<<q
    v=A.reshape(hi,2,lo,hi,2,lo)
    return v[:,0,:,:,0,:],v[:,0,:,:,1,:],v[:,1,:,:,0,:],v[:,1,:,:,1,:]
def fwd(A):   # slot (0,0)->I, (0,1)->X, (1,0)->Y, (1,1)->Z ; value = Tr(P M) per qubit
    for q in range(N):
        a,b,c,d=views(A,q)
        s=a+d; t=a-d; a[...]=s; d[...]=t
        s=b+c; t=1j*(b-c); b[...]=s; c[...]=t
def inv(A):
    for q in range(N):
        a,b,c,d=views(A,q)
        s=(a+d)*0.5; t=(a-d)*0.5; a[...]=s; d[...]=t
        s=(b-1j*c)*0.5; t=(b+1j*c)*0.5; b[...]=s; c[...]=t
r=np.arange(D,dtype=np.int64)
pc=np.array([bin(i).count("1") for i in range(D)],dtype=np.int8)
mask=pc[(r[:,None]|r[None,:])]; mask=(mask>=1)&(mask<=K)
rng=np.random.default_rng(seed)
if os.path.exists(out+".npy") and os.path.exists(out+".json"):
    V=np.load(out+".npy").astype(cdt); log=[tuple(x) for x in json.load(open(out+".json"))["log"]]
    print("resumed at it",len(log),flush=True)
else:
    V=(rng.standard_normal((D,R))+1j*rng.standard_normal((D,R))).astype(cdt); V/=np.linalg.norm(V); log=[]
Q=np.linalg.qr(np.hstack([V,(rng.standard_normal((D,8))+1j*rng.standard_normal((D,8))).astype(cdt)]))[0]
t0=time.time()-(log[-1][1] if log else 0)
def save(extra={}):
    np.save(out+".npy",V); json.dump(dict(N=N,K=K,R=R,seed=seed,equal=EQ,log=log,**extra),open(out+".json.tmp","w")); os.replace(out+".json.tmp",out+".json")
for it in range(len(log),iters):
    A=V@V.conj().T
    fwd(A)
    viol=float(np.sqrt(np.sum(np.abs(A[mask])**2)/D))   # Hilbert-Schmidt distance of rho to the K-uniform affine set
    A[mask]=0; A[0,0]=1.0
    inv(A)
    for _ in range(3): Q=np.linalg.qr(A@Q)[0]
    H=Q.conj().T@A@Q; ev,U=np.linalg.eigh((H+H.conj().T)/2); ev=ev[::-1]; U=U[:,::-1]; Q=(Q@U).astype(cdt)
    lam=np.full(R,1.0/R) if EQ else np.clip(ev[:R].real,0,None)
    V=(Q[:,:R]*np.sqrt(lam)).astype(cdt)
    log.append((it,time.time()-t0,viol,float(ev[R].real)))
    if it%10==0: print("it %5d %7.0fs  dist %.4e  lam_{R+1} %.2e"%log[-1],flush=True)
    if it%25==0: save()
    if viol<1e-9: break
lam=np.sort(np.linalg.eigvalsh(V.conj().T@V))[::-1]
save(dict(spectrum=(lam/lam.sum()).tolist(),finished=True))
print("DONE final dist %.3e"%log[-1][2],"spectrum",np.round(lam/lam.sum(),4).tolist())
