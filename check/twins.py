"""Exact checks of the two twin constructions and the collision identities."""
from fractions import Fraction
from itertools import product
from random import Random


def certify_signing(rows):
    """Sylvester's criterion for 8I - SS^T, using integer elimination."""
    n = len(rows)
    matrix = [[8 * int(i == j) - sum(v * rows[j].get(k, 0) for k, v in row.items())
               for j in range(n)] for i, row in enumerate(rows)]
    prev = 1
    for i in range(n):
        pivot = matrix[i][i]
        if pivot <= 0:
            return False
        for j in range(i + 1, n):
            for k in range(i + 1, j + 1):
                x = matrix[j][k]*pivot - matrix[j][i]*matrix[i][k]
                assert x % prev == 0
                matrix[j][k] = matrix[k][j] = x // prev
        prev = pivot
    return True


def tower():
    # Keep the first two rows as the marked pair in every lift.
    adj = [list(range(3)) for _ in range(3)]
    rng = Random(29)
    for level in range(6):
        m = len(adj)
        graph = [sorted(m+j for j in row) for row in adj]
        graph += [[i for i in range(m) if j in adj[i]] for j in range(m)]
        yield graph
        if level == 5:
            break
        for _ in range(500):
            rows = [{j: 1 if i < 2 else (-1)**rng.randrange(2) for j in row}
                    for i, row in enumerate(adj)]
            if certify_signing(rows):
                break
        else:
            raise AssertionError("no certificate found")
        adj = [[j + m*(sheet ^ (sign < 0)) for j, sign in row.items()]
               for sheet in (0, 1) for row in rows]


def odd_example():
    # F_9 = F_3[i], i^2 = 2.  Encode a+b*i as a+3b.
    F = range(9)
    def plus(x,y):
        return (x+y)%3 + 3*((x//3+y//3)%3)
    def times(x,y):
        a,b,c,d = x%3, x//3, y%3, y//3
        return (a*c+2*b*d)%3 + 3*((b*c+a*d)%3)
    s = 5  # 2+i
    assert all(times(x,x) not in (s,4) for x in F)
    # E = F_9[t], t^2 = s. Conjugate by t -> -t.
    E = list(product(F, repeat=2))
    def add(x,y):
        return plus(x[0],y[0]), plus(x[1],y[1])
    def mul(x,y):
        a,b = x
        c,d = y
        return plus(times(a,c),times(s,times(b,d))), plus(times(b,c),times(a,d))
    def neg(x):
        return mul((2,0),x)
    def bar(x):
        return x[0], times(2,x[1])
    def inv(x):
        return next(y for y in E if mul(x,y)==(1,0))
    h = inv((1,1))
    u = mul((0,2),h)
    scale = inv(next(x for x in E if mul(x,x)==u))
    gens = []
    for c,e in product(range(3), repeat=2):
        if (c*c-2*e*e)%3 == 2:
            x = times(c+3*e,4)
            y = c+3*((-e)%3)
            gens.append((scale,mul(scale,mul(h,(x,0))),mul(scale,mul(h,(y,0))),scale))
    def matmul(g,f):
        return tuple(add(mul(g[i],f[j]),mul(g[i+1],f[j+2]))
                     for i in (0,2) for j in (0,1))
    def key(g):
        # Two determinant-one lifts define the same left orbit precisely
        # when g^{-1} bar(g) agrees. This also identifies g and -g.
        a,b,c,d = g
        assert add(mul(a,d),neg(mul(b,c))) == (1,0)
        return matmul((d,neg(b),neg(c),a),tuple(map(bar,g)))
    reps = [((1,0),(0,0),(0,0),(1,0))]
    ids = {key(reps[0]):0}
    graph = []
    for g in reps:
        row = []
        for z in gens:
            f = matmul(g,z)
            k = key(f)
            if k not in ids:
                ids[k] = len(reps)
                reps.append(f)
            row.append(ids[k])
        graph.append(sorted(row))
    assert len(graph)==738
    return graph


def check(adj, bipartite):
    n = len(adj)
    d = len(adj[0])
    q = d-1
    color = {0:0}
    queue = [0]
    for v in queue:
        assert len(set(adj[v]))==len(adj[v])==d and v not in adj[v]
        for w in adj[v]:
            assert v in adj[w]
            if w not in color:
                color[w] = 1-color[v]
                queue.append(w)
    assert len(color)==n
    assert all(color[w]!=color[v] for v in queue for w in adj[v]) == bipartite
    twin = next(i for i in range(1,n) if adj[i]==adj[0])
    counts = []
    for start in (0,twin):
        paths = {(start,w):1 for w in adj[start]}
        rows = [[int(w==start) for w in range(n)]]
        for t in range(1,25):
            row = [0]*n
            nxt = {}
            for (v,w),a in paths.items():
                row[w] += a
                for y in adj[w]:
                    if y!=v:
                        nxt[w,y] = nxt.get((w,y),0)+a
            assert sum(row)==d*q**(t-1)
            rows.append(row)
            paths = nxt
        counts.append(rows)
    def scaled(row,t):
        return Fraction(q**t * sum(x*x for x in row),sum(row)**2)
    for start,rows,other in ((0,*counts),(twin,*counts[::-1])):
        for t,row in enumerate(rows):
            if t>=2:
                c = 1 if t==2 else d*q**(t-3)
                rem = [x - y*(sum(row)//(q*c)) for x,y in zip(row,other[t-2])]
                assert min(rem)>=0 and sum(rem)==d*(q-1)*q**(t-2)
                assert scaled(row,t) >= scaled(other[t-2],t-2)+Fraction(q-1,d)
            assert scaled(row,t) >= Fraction((t//2)*(q-1),d)
            if 1<=t<=12:
                # Pairs with maximal common suffix removed.
                pairs = d*q**(t-1) + rows[2*t][start]
                pairs += sum((q-1)*q**(t-j-1)*rows[2*j][start]
                             for j in range(1,t))
                assert pairs == sum(x*x for x in row)
    if n==738:
        assert [sum(x*x for x in counts[0][t]) for t in (7,8)] == [19212,134632]
    m = next(t for t in range(25) if q**t >= n)
    print('degree',d,'vertices',n,'m',m,'ordered pair counts',
          *(sum(x*x for x in counts[0][t]) for t in (m,m+1)))


if __name__ == '__main__':
    for graph in tower():
        check(graph, True)
    check(odd_example(), False)
