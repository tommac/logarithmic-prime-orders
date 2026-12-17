"""Finite arithmetic checks. Standard-library Python 3.9 or newer."""
from collections import Counter
from math import gcd, log, prod

def require(ok, label):
    if not ok:
        raise ValueError(label)

def factor(n):
    fac={}
    p=2
    while p*p<=n:
        while n%p==0:
            fac[p]=fac.get(p,0)+1
            n//=p
        p+=1 if p==2 else 2
    if n>1:
        fac[n]=1
    return fac

def divs(n):
    return [i for i in range(1,n+1) if n%i==0]

def jordan(n,r):
    out=n**r
    for p in factor(n):
        out=out//p**r*(p**r-1)
    return out

def order(a,b,p,n):
    r=a*pow(b,-1,p)%p
    return next(i for i in divs(n) if pow(r,i,p)==1)

def arithmetic():
    counts=[0,0,0]
    maximum=0
    witness=None
    for a in range(2,27):
        for b in range(1,a):
            if gcd(a,b)>1: continue
            cyclo={}
            for n in range(1,33):
                N=a**n-b**n
                if N>10**11: break
                ds=divs(n)
                cofactor=prod(cyclo[d] for d in ds if d!=n)
                require(N%cofactor==0,"cyclotomic divisibility")
                cyclo[n]=N//cofactor
                if n<2: continue
                counts[0]+=1
                f=factor(N)
                require(prod(p**k for p,k in f.items())==N,"factorization")
                mass={d:1 for d in ds}
                base={d:1 for d in ds}
                lift=1
                for p,k in f.items():
                    counts[1]+=1
                    d=order(a,b,p,n)
                    g=factor(a**d-b**d)[p]
                    require(factor(cyclo[d])[p]==g,"primitive part")
                    mass[d]*=p**k
                    base[d]*=p**g
                    lift*=p**(k-g)
                    if p%2:
                        require(k==g+factor(n).get(p,0),"LTE")
                        require(pow(a,p-1,p**g)==pow(b,p-1,p**g),"Fermat depth")
                        require(pow(a,p-1,p**(g+1))!=pow(b,p-1,p**(g+1)),"exact depth")
                require(prod(mass.values())==N,"order partition")
                require(prod(base.values())*lift==N,"primitive partition")
                require(n*(a+b)%lift==0,"mass moved")
                for d in ds:
                    require(cyclo[d]%base[d]==0,"attribution")
                    counts[2]+=1
                tv=sum(abs(log(mass[d])/log(N)-jordan(d,1)/n) for d in ds)/2
                if tv>maximum:
                    maximum=tv
                    witness=(a,b,n)
                bound=(sum(2**len(factor(d)) for d in ds)*log(a)+2*log(n*(a+b)))/log(N)
                require(tv<=bound+1e-12,"TV numerical check")
    print("Power triples, prime factors, divisor classes",counts)
    print("Largest empirical TV in this small sample",round(maximum,8),"at",witness)

def gcd_laws():
    for n in range(1,101):
        ds=divs(n)
        c1=Counter(n//gcd(n,i) for i in range(1,n+1))
        c2=Counter(n//gcd(n,i,j) for i in range(n) for j in range(n))
        for d in ds:
            require(c1[d]==jordan(d,1) and c2[d]==jordan(d,2),"gcd counts")
        require(sum(2**len(factor(d)) for d in ds)==prod(2*a+1 for a in factor(n).values()),"tau")
    print("Exact cyclic and rank-two order distributions for n=1 through 100")

def entropy_checks():
    for n in range(2,151):
        ds=divs(n)
        for k in (1,2):
            for theta in (0.2,0.5,0.8):
                from math import exp
                c=log(theta/(1-theta))
                Y=log(n)
                if Y<=1: continue
                L=log(Y)
                if k+c/L<=0: continue
                a=sum(1/d**k for d in ds if log(d)>=theta*Y)
                b=exp(-(k+c/L)*theta*Y)*sum(d**(c/L) for d in ds)
                require(a<=b+1e-12,"weighted divisor inequality")
    print("Finite tilted divisor bound for n through 150")

if __name__=="__main__":
    arithmetic()
    gcd_laws()
    entropy_checks()
    print("PASS")

