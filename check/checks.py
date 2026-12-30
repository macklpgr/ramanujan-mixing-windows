"""Exact checks of the two graph bounds and the path-count recurrence."""
from fractions import Fraction

def ceil_log(N,q):
    m=0
    while q**m<N: m+=1
    return m

def check(name, adj, side=None):
    n=len(adj)
    q=len(adj[0])-1
    assert q>=2
    edges=[(u,v) for u,row in enumerate(adj) for v in row]
    assert len(set(edges))==n*(q+1)
    assert all(u in adj[v] and u!=v for u,v in edges)
    if side: assert all(side[u]!=side[v] for u,v in edges)
    lookup={a:i for i,a in enumerate(edges)}
    nxt=[[lookup[v,w] for w in adj[v] if w!=u] for u,v in edges]
    def test(row,t,start,parity,directed):
        N=len(row)
        total=sum(row)
        mult=2 if parity else 1
        assert total==(q**t if directed else (1 if not t else (q+1)*q**(t-1)))
        diff=sum(abs(N*a-(total*mult if not parity or parity[i]==(parity[start]+t)%2 else 0))
                 for i,a in enumerate(row))
        den=2*N*total
        m=ceil_log(N,q)
        if t>=m:
            k=(t-m)//2
            excess=max(0,diff*q**k-den*(1+k))
            assert excess**2 <= (k*k*q*den**2 if directed else 0)
        assert diff*N>=den*(N-mult*total)
    counted=0
    shifts=0
    for directed in (False,True):
        parity=[side[u] for u,v in edges] if directed and side else side
        for start in range(len(edges) if directed else n):
            history=[]
            ev=[int((i if directed else u)==start) for i,(u,v) in enumerate(edges)]
            for t in range(ceil_log(len(edges),q)+16):
                if directed: row=ev
                else:
                    row=[0]*n
                    if not t: row[start]=1
                    else:
                        for (_,v),c in zip(edges,ev): row[v]+=c
                    if t>=2:
                        factor=q+1 if t==2 else q
                        assert row==[sum(history[-1][v] for v in adj[u])-factor*history[-2][u] for u in range(n)]
                    history.append(row)
                    # E_t^2 in two ways, using exact ordered-pair counts.
                    a=2 if side else 1
                    total=sum(row)
                    pairs=sum(c*c for c in row)
                    e2=Fraction(n*pairs, total**2)-a
                    assert e2==Fraction(sum((n*c-(a*total if not side or
                        side[i]==(side[start]+t)%2 else 0))**2
                        for i,c in enumerate(row)), n*total**2)
                    if t>=ceil_log(n,q):
                        h=(t-ceil_log(n,q))//2
                        base=history[t-2*h]
                        y=Fraction(n*sum(c*c for c in base),sum(base)**2)-a
                        x=q**(2*h)*e2
                        # |sqrt(x)-sqrt(y)| <= 2h without rounding roots.
                        assert x>=0 and y>=0
                        assert max(0,x+y-4*h*h)**2<=4*x*y
                        shifts+=1
                test(row,t,start,parity,directed)
                counted+=1
                if t or directed:
                    new=[0]*len(edges)
                    for c,idx in zip(ev,nxt):
                        for j in idx: new[j]+=c
                    ev=new
    print(name, counted, "distance checks,", shifts, "collision shifts")
    return counted

count=0
for n in range(4,10):
    count+=check('complete '+str(n), [[j for j in range(n) if i!=j] for i in range(n)])
for n in range(3,8):
    side=[i//n for i in range(2*n)]
    count+=check('balanced bipartite '+str(n), [[j for j in range(2*n) if side[i]!=side[j]] for i in range(2*n)],side)
for d in (3,4,5):
    count+=check('cube '+str(d),[[i^(1<<j) for j in range(d)] for i in range(1<<d)], [bin(i).count('1')%2 for i in range(1<<d)])
V=[{i,j} for i in range(5) for j in range(i)]
count+=check('Petersen',[[j for j,b in enumerate(V) if not a&b] for a in V])
count+=check('triangular prism', [[(i+1)%3+3*(i//3),(i-1)%3+3*(i//3),(i+3)%6] for i in range(6)])
# Both repeated-root endpoints on the scalar recurrence.
for r in range(2,12):
    q=r*r
    for sign in (-1,1):
        a,b=q+1,2*sign*q
        for _ in range(200):
            c=2*sign*b-a
            assert abs(c-a)<=2*(q+1)
            assert a*a+b*b-2*sign*a*b==(q-1)**2
            a,b=b,c
print('Total exact distance tests',count)

# Biregular extension. Duplicate each column of the 6x6 incidence with
# offsets 0,1,2. Its positive singular values are sqrt(2) times 3,2,2,1.
# Two independent left null directions are the period-three zero-sum functions.
def bigraph(reverse):
    K,k=5,2
    Q=K*k
    E=[(u,2*v+c) for u in range(6) for v in range(6) for c in range(2) if (v-u)%6 in (0,1,2)]
    U,V=([0,1,-1],[1,0,-1])
    if reverse: E=[(b,a) for a,b in E]
    N=len(E)
    # P is the unnormalized two-step operator on directed edges.
    P=[[j for j,(w,z) in enumerate(E) if u!=w and v!=z and (w,v) in E] for u,v in E]
    assert all(len(row)==Q for row in P)
    for f in (U,V):
        g=[f[(b if reverse else a)%3] for a,b in E]
        assert all(sum(g[j] for j in row)==-K*g[i] for i,row in enumerate(P))
    for start in range(N):
        hist=[[int(j==start) for j in range(N)]]
        for t in range(1,17):
            row=[0]*N
            for i,prev in enumerate(hist[-1]):
                for j in P[i]: row[j]+=prev
            assert sum(row)==Q**t
            hist.append(row)
            if t>=3:
                # N Q^t times the filtered centered distribution, in counts.
                diff=[N*(row[j]-Q*hist[t-2][j]+K*(hist[t-1][j]-Q*hist[t-3][j]))
                      -(Q**t-Q**(t-1))*(k+1)//k for j in range(N)]
                for f in (U,V):
                    assert sum(v*f[(b if reverse else a)%3] for v,(a,b) in zip(diff,E))==0
                # 2+2 sqrt(10) < 9 and 1+sqrt(10)/2 < 3.
                assert sum(d*d for d in diff) <= (N*27)**2*Q**t
    return N*14
print('Biregular checks, both orientations', bigraph(False)+bigraph(True))
