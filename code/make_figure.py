"""Figure 1 of the paper. (a) running mean of E_n on three lines against the limit of Theorem 3.1;
(b) partial sums of the series C_L of Theorem 5.1.
E_n is computed from the exact decomposition E_n = A_n + Delta(U_2n) + K_n (Prop. 3.2):
primes <= 2N+1 directly, plus the known Lucas-Wieferich primes below 1e8 (LW_BIG)."""
import math, subprocess, sys, os
import numpy as np, mpmath as mp
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
HERE=os.path.dirname(os.path.abspath(__file__))
N=20000
# line -> (limit of Thm 3.1 evaluated as in Section 6, LW primes in (2N, 1e8] as (p, index k))
LINES={(1,2):(0.6953,[(96479,2)]),(2,3):(1.1234,[(65519,36)]),(6,11):(1.6807,[])}
def v2(x):
    return (x&-x).bit_length()-1
def rad(n):
    r=1;d=2
    while d*d<=n:
        if n%d==0:
            r*=d
            while n%d==0:n//=d
        d+=1
    return r*(n if n>1 else 1)
def lucasU(P,Q,n,M):
    # U_n mod M by matrix powers
    def mul(A,B): return [[(A[0][0]*B[0][0]+A[0][1]*B[1][0])%M,(A[0][0]*B[0][1]+A[0][1]*B[1][1])%M],[(A[1][0]*B[0][0]+A[1][1]*B[1][0])%M,(A[1][0]*B[0][1]+A[1][1]*B[1][1])%M]]
    R=[[1,0],[0,1]];A=[[P%M,(-Q)%M],[1,0]]
    while n:
        if n&1:R=mul(R,A)
        A=mul(A,A);n>>=1
    return R[1][0]
def legendre(a,p):
    t=pow(a%p,(p-1)//2,p); return -1 if t==p-1 else t
def series(P,Q,lwbig):
    D=P*P-4*Q
    delta=np.array([float(x) for x in subprocess.run([os.path.join(HERE,"delta_n"),str(P),str(Q),str(N)],capture_output=True,text=True).stdout.split()])
    for p,k in lwbig:
        tau=(p-legendre(D,p))//k; assert lucasU(P,Q,tau,p)==0
        tp=tau//2 if tau%2==0 else tau; r=1
        while lucasU(P,Q,tau,p**(r+1))==0: r+=1
        delta[tp-1::tp]+=(r-1)*math.log(p)
    mp.mp.dps=60; th=mp.atan2(mp.sqrt(-D),P)
    A=np.array([-float(mp.log(abs(mp.sin(2*n*th)))) for n in range(1,N+1)])
    bad=[p for p in range(2,2*abs(D)+1) if (2*D)%p==0 and rad(p)==p and all(p%q for q in range(2,p)) and Q%p]
    K=np.zeros(N); U=[0,1];V=[2,P]; base=math.log(2)+0.5*math.log(-D)-math.log(rad(2*Q*-D))
    M=4*math.prod(bad) if bad else 4
    for m in range(2,2*N+1): U.append((P*U[-1]-Q*U[-2])%M); V.append((P*V[-1]-Q*V[-2])%M)
    for n in range(1,N+1):
        v2V=0 if V[n]%2 else 1; v2U=0 if U[n]%2 else 1
        e=min(2*v2V, v2(-D)+2*v2U, 2) if Q%2 else 0
        K[n-1]=base-e*math.log(2)+sum(math.log(p) for p in bad if U[2*n]%p==0)
    return A+delta+K
def check_exact(P,Q,E):
    D=P*P-4*Q;U=[0,1];V=[2,P]
    for m in range(2,31):U.append(P*U[-1]-Q*U[-2]);V.append(P*V[-1]-Q*V[-2])
    for n in range(2,25):
        a,b,c=V[n]**2,-D*U[n]**2,4*Q**n;g=math.gcd(a,b)
        e=math.log(c//g)-math.log(rad(a//g)*rad(b//g)*rad(c//g))
        assert abs(e-E[n-1])<1e-7,(P,Q,n,e,E[n-1])
def CL(NP=2_000_002):
    phi=np.arange(NP,dtype=np.int64);isp=np.ones(NP,bool);isp[:2]=False
    for i in range(2,NP):
        if phi[i]==i:
            phi[i::i]-=phi[i::i]//i
            if i*i<NP:isp[i*i::i]=False
    h=np.zeros(NP)
    for d in range(1,NP):h[d::d]+=phi[d]*(2 if d%2==0 else 1)/d
    ps=np.nonzero(isp[:NP-1])[0];ps=ps[ps>2]
    t=np.log(ps)*(h[ps-1]+h[ps+1]-2)/(2*(ps.astype(float)**2-1))
    return ps,np.cumsum(t)
INK="#1f1f1f";SUB="#6b6b6b";COL=["#257de0","#f47230","#00b894"]
plt.rcParams.update({"font.size":9,"axes.edgecolor":"#b0b0b0","axes.linewidth":0.6,"xtick.color":SUB,"ytick.color":SUB,"axes.labelcolor":INK,"text.color":INK,"font.family":"serif","mathtext.fontset":"cm"})
fig,(a1,a2)=plt.subplots(1,2,figsize=(7.2,3.0),gridspec_kw={"width_ratios":[1.45,1]})
x=np.arange(1,N+1)
for (line,(lim,lw)),c in zip(LINES.items(),COL):
    E=series(*line,lw);check_exact(*line,E)
    run=np.cumsum(E)/x
    print(line,"M(N)=%.4f limit=%.4f"%(run[-1],lim))
    a1.axhline(lim,color=c,lw=0.9,ls=(0,(4,3)),alpha=0.75)
    a1.plot(x[9:],run[9:],color=c,lw=1.3)
    a1.text(N*1.12,lim,r"$(%d,%d)$"%line,color=INK,va="center",fontsize=9)
a1.set_xscale("log");a1.set_xlim(10,N*1.0);a1.set_xlabel(r"$N$");a1.set_ylabel(r"$\frac{1}{N}\sum_{n\leq N}E_n$")
a1.set_title("(a) running mean of the excess (solid)\nand limit of Theorem 3.1 (dashed)",fontsize=9,loc="left")
ps,cs=CL();print("C_L partial",cs[-1])
a2.axhline(0.87973,color=SUB,lw=0.9,ls=(0,(4,3)))
a2.plot(ps,cs,color=COL[0],lw=1.3)
a2.text(4,0.895,r"$C_L=0.87973\ldots$",color=INK,fontsize=9,va="bottom")
a2.set_xscale("log");a2.set_xlim(3,2e6);a2.set_ylim(0,1.0);a2.set_xlabel(r"$p$");a2.set_ylabel("partial sum over primes $\\leq p$")
a2.set_title("(b) the series defining $C_L$\n(Theorem 5.1)",fontsize=9,loc="left")
for a in (a1,a2):
    a.spines["top"].set_visible(False);a.spines["right"].set_visible(False);a.grid(True,axis="y",color="#e6e6e6",lw=0.5);a.set_axisbelow(True)
fig.tight_layout(w_pad=3.5)
out=sys.argv[1] if len(sys.argv)>1 else "fig1.pdf"
fig.savefig(out);fig.savefig(out.replace(".pdf",".png"),dpi=200)
