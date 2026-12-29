"""Checks for the ordinary-walk deductions. Python 3, no external packages."""
from math import log, sqrt, exp, pi, comb, fsum, floor
from collections import Counter

def verify(adj, block, label):
    # Sphere projection and the radial recursion use independent path counts.
    n = len(adj)
    assert all(i in adj[j] and j!=i for i,row in enumerate(adj) for j in row)
    count=0
    for x in range(n):
        spheres=[Counter({x:1})]
        directed=Counter({(-1,x):1})
        simple=Counter({x:1})
        radial=Counter({0:1})
        for t in range(1,25):
            d=len(adj[next(iter(simple))])
            assert all(len(adj[i])==d for i in simple)
            nxt=Counter()
            for (prev,i),w in directed.items():
                for j in adj[i]:
                    if j!=prev: nxt[i,j]+=w
            directed=nxt
            sphere=Counter()
            for (_,j),w in directed.items(): sphere[j]+=w
            spheres.append(sphere)
            nxt=Counter()
            for i,w in simple.items():
                for j in adj[i]: nxt[j]+=w
            simple=nxt
            nxt=Counter()
            for i,w in radial.items():
                if i:
                    nxt[i-1]+=w
                    nxt[i+1]+=(d-1)*w
                else: nxt[1]+=d*w
            radial=nxt
            if t%block: continue
            projected=Counter()
            for j,w in radial.items():
                k,r=divmod(w,sum(spheres[j].values()))
                assert r==0
                for i,z in spheres[j].items(): projected[i]+=k*z
            assert projected==simple
            count+=1
    print(label,count,'exact radial decompositions')

verify([[(i+1)%3+3*(i//3),(i-1)%3+3*(i//3),(i+3)%6] for i in range(6)],1,'triangular prism')
verify([[i^1,i^2,i^4] for i in range(8)],1,'cube')
bi=[[] for _ in range(18)]
for x in range(6):
    for j in range(12):
        if (j//2-x)%6 in (0,1,2):
            bi[x].append(6+j)
            bi[6+j].append(x)
verify(bi,2,'degrees 6 and 3, both starts')

def radial_law(a,b,t):
    # Integer probabilities for length t in blocks. a,b are the numbers
    # of outward choices at even/odd distances, or b=0 for regular walks.
    law=[1]
    for step in range(t*(1+bool(b))):
        k=b if step%2 and b else a
        dst=[0]*(len(law)+1)
        dst[1]=(k+1)*law[0]
        for i in range(1,len(law)):
            dst[i-1]+=law[i]
            dst[i+1]+=k*law[i]
        law=dst
    return law[::2] if b else law

def tilted(a,b,t):
    B=a*(b or 1)
    dist=radial_law(a,b,t)
    tot=sum(dist)
    assert tot==((a+1)*(b+1))**t
    for p in (1.1, 1.5, 1.9):
        tilt=log(B)*(1-1/p)
        M=(B*exp(-tilt)+exp(tilt)+(a+b if b else 0))/((a+1)*(b+1))
        wt=[z/tot*exp(-tilt*j)/M**t for j,z in enumerate(dist)]
        assert 0<fsum(wt)<1+1e-11
        assert max(wt)*sqrt(t)<6
        ratio=fsum(z**p for z in wt)*t**((p-1)/2)
        assert 0.001<ratio<5
    print('outgoing',a,b,'blocks',t,'tilt checks passed')

for a,b in [(2,0),(5,0),(5,2),(2,5),(7,3)]:
    for t in (16,64,256): tilted(a,b,t)

# At the entropy transition compare the exact free shortfall to the
# normal shortfall, avoiding a floating-point subtraction of normal tails.
def shortfall(t,q=2):
    v=(q-1)/(q+1)
    sig=2*sqrt(q)/(q+1)
    z=sqrt(log(t)-2*log(log(t)))
    L=t*v-sig*sqrt(t)*z
    j=floor((L+t)/2)
    term=(comb(t,j)*q**j)/(q+1)**t
    deficit=[]
    while j>=0 and term:
        deficit.append((L+t-2*j)*term)
        term*=j/((t-j+1)*q)
        j-=1
    # integrate the standard normal density against the positive part
    gaussian=sig*sqrt(t)/sqrt(2*pi)*fsum((i+0.5)*1e-6*exp(-0.5*(z+(i+0.5)*1e-3)**2)
                                         for i in range(11000))
    exact=fsum(deficit)
    print('blocks',t,'free shortfall',round(exact,6),'normal',round(gaussian,6))
    assert abs(exact/gaussian-1)<0.25
for t in (128,1024,8192,65536): shortfall(t)

# Reproduce the exact tilted-law calculation, with b a fourth power.
from fractions import Fraction
from math import prod
def exact_tilt(outs):
    b=prod(outs)
    c=round(b**0.25)
    assert c**4==b
    block=len(outs)
    denom=prod(d+1 for d in outs)
    M=(Fraction(b,c)+c+(sum(outs) if block==2 else 0))/denom
    law=Counter({(0,0):1})
    for t in range(1,33):
        for d in outs:
            nxt=Counter()
            for (i,j),z in law.items():
                nxt[i+1,j+1]+=z*d
                nxt[i-1,abs(j-1)]+=z
            law=nxt
        sums=Counter()
        total=0
        for (i,j),cnt in law.items():
            assert i%block==j%block==0 and j>=i
            i,j=i//block,j//block
            prob=Fraction(cnt,denom**t)*Fraction(c)**(-i)/M**t
            total+=prob
            sums[j]+=prob*Fraction(c)**(i-j)
        assert total==1
        radial=radial_law(outs[0],outs[1] if block==2 else 0,t)
        for j,u in enumerate(radial):
            assert sums[j]==Fraction(u,denom**t)*Fraction(c)**(-j)/M**t
for outs in [(16,),(2,8),(8,2),(128,2),(2,128)]: exact_tilt(outs)
print('160 exact tilted laws passed')
