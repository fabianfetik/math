"""A second checker. The only required inputs are the proof and witnesses."""
from collections import Counter
from itertools import chain, combinations, permutations
from math import lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
source = Path(__file__).resolve().parent
C = 48
unit = lcm(*range(1, C))
price = [0, 0] + [unit // i for i in range(2, C)] + [0]
count = Counter()
period = Counter()
points = []
second = []


def canonical(edges):
    degree = Counter(chain.from_iterable(edges))
    targets = sorted(degree.values())
    def images():
        for p in permutations(degree):
            if list(map(degree.get, p)) == targets:
                number = dict(zip(p, range(len(p))))
                yield tuple(sorted(tuple(sorted(map(number.get, edge))) for edge in edges))
    return min(images())


def types():
    # Build every tree by leaf attachment, then add all remaining edges at once.
    trees = {((0, 1),)}
    graphs = set()
    for v in range(2, 9):
        for tree in trees:
            extras = set(combinations(range(v), 2)) - set(tree)
            for k in range(9-v):
                for rest in combinations(extras, k):
                    graphs.add(canonical(tree+rest) if k else tree)
        if v < 8:
            trees = {canonical(t+((j, v),)) for t in trees for j in range(v)}
    return sorted(graphs, key=lambda g: (len(g), g))


def bipartite(edges):
    color = {0: 0}
    while True:
        old = len(color)
        for u, v in edges:
            if u in color:
                u, v = v, u
            if v in color:
                if color.setdefault(u, 1-color[v]) == color[v]:
                    return False
        if len(color) == old:
            return True


def matchings(edges):
    masks = {0: set()}
    for j, edge in enumerate(edges):
        masks.update({m+(1<<j): used.union(edge) for m, used in masks.items()
                      if used.isdisjoint(edge)})
    return set(masks)


def permits(days, f, length, marker):
    # A missing edge is forced at the centre exactly when the two adjacent
    # runs of absences, plus that day, reach its deadline.
    active = {1<<i: d for i, d in enumerate(f) if d <= length}
    states = {(0,)*len(active)}
    halfdays = {m & sum(active) for m in days}
    maximal = [m for m in halfdays if not any((m|r) != m for r in active if (m|r) in halfdays)]
    for _ in range(length//2):
        next_states = set()
        for x in states:
            for m in maximal:
                y = tuple(0 if m&r else a+1 for r,a in zip(active,x))
                if all(t<d for t,d in zip(y,active.values())):
                    next_states.add(y)
        states = next_states
    # Directly pair half-states. Each half may be reversed.
    rows = list(states)
    for k, x in enumerate(rows):
        for y in rows[k:]:
            must = sum(r for r,a,b in zip(active,x,y) if a+b+1 >= active[r])
            if (must | (1<<marker)) in days:
                return True
    return False


def check_word(days, word, f, cyclic=True, omit=None):
    assert word and set(word) <= days
    for i, d in enumerate(f):
        if i == omit:
            continue
        absent = 0
        for m in word*(2 if cyclic else 1):
            absent = 0 if m & (1<<i) else absent+1
            assert absent < d
        if cyclic:
            assert any(m & (1<<i) for m in word)


def check_graph(gid, edges, records):
    n = len(edges)
    I = range(n)
    days = matchings(edges)
    pairs = list(combinations(I, 2))
    copy = {(i,j) for i in I for j in I if i!=j and
            all((m | (1<<i)) in days for m in days if m & (1<<j))}
    if any((j,i) in copy for i,j in copy):
        count['twins'] += 1
        return
    assert next(records).split() == ['G', str(gid)]
    compatible = {(i,j) for i,j in pairs if ((1<<i)+(1<<j)) in days}
    automorphisms = [p for p in permutations(I) if
                     {tuple(sorted((p[i],p[j]))) for i,j in compatible} == compatible]
    order = [(i,j,True) for i,j in copy]
    for p in automorphisms[1:]:
        i = next(i for i in I if p[i] != i)
        order.append((i,p[i],False))
    tests = []
    for m in range(1, 1<<n):
        rank = max(d.bit_count() for d in days if m|d == m)
        S = [i for i in I if m & (1<<i)]
        if rank == 1 and all(any(((1<<i)|(1<<j)) in days for j in S) for i in I):
            tests.append((S, 5*unit//6))
        if rank == 2 and len(S)>=5:
            tests.append((S, 5*unit//3))
    L,Z = (5,5)
    if n==6:
        L,Z = (9,9) if bipartite(edges) else (11,11)
    if n==7:
        L,Z = (21,21) if bipartite(edges) else (39,47)

    def tighten(lo, hi):
        # If any coordinate is capped, the uncapped sum must be strictly
        # below the limit. The strict comparison costs one integer unit.
        while True:
            a, b = list(lo), list(hi)
            for i,j,strict in order:
                a[j] = max(a[j], min(C, lo[i]+strict))
                b[i] = min(b[i], hi[j]-int(strict and hi[j]<C))
            for S, limit in tests:
                room = limit - sum(price[hi[j]] for j in S)
                caps = sum(hi[j]==C for j in S)
                if room < int(caps > 0):
                    return None
                for j in S:
                    budget = room + price[hi[j]] - int(caps > (hi[j]==C))
                    bound = (unit+budget-1)//budget if budget else C
                    a[j] = max(a[j], min(C, bound))
            if any(x>y for x,y in zip(a,b)):
                return None
            if (a,b) == (lo,hi):
                return a,b
            lo,hi = a,b

    stack = [([2]*n,[C]*n)]
    while stack:
        count['boxes'] += 1
        endpoints = tighten(*stack.pop())
        if not endpoints:
            continue
        a, b = endpoints
        op,*fields = next(records).split()
        data = list(map(int,fields))
        count[op] += 1
        if op == 'W':
            check_word(days, data, a)
            period[n] = max(period[n], len(data))
            continue
        if op == 'B':
            i,x = data
            assert i in I and a[i]<=x<b[i]
            stack.extend([(a, b[:i]+[x]+b[i+1:]), (a[:i]+[x+1]+a[i+1:], b)])
            continue
        length,i,*rest = data
        assert 1 <= length < C and length % 2
        if op == 'H':
            assert not rest and i in I and any(b[j]>length for j in I if i!=j)
            assert not permits(days,b,length,i)
            continue
        if op == 'P':
            j, = rest
            assert j in I and i in I and i!=j
            assert not permits(days,a[:j]+[C]+a[j+1:],length,i)
        else:
            assert op == 'M' and not rest and length<=Z
            for z in I:
                if a[z] == max(a):
                    assert not permits(days,a,length,z)
            if length > L:
                assert i in I and not permits(days,a,L,i)
            else:
                assert i == -1
            if sorted(a)[-2] <= length:
                second.append(sorted(a)[-2])
                if bipartite(edges):
                    # price[C] is zero. Only fixed entries use the lower corner.
                    high = [x if x<=length else y for x,y in zip(a,b)]
                    if all(sum(price[high[t]] for t in S) < limit
                           for S,limit in tests if limit==5*unit//6):
                        strict_lengths.append(length)
                        assert length <= 7
            if length > 21:
                assert max(a)<=16 and a.count(max(a))==1 and n==7 and L==39
                vertices = set(chain.from_iterable(edges))
                vertex_group = set()
                for p in permutations(range(len(vertices))):
                    image = [tuple(sorted(map(p.__getitem__,edge))) for edge in edges]
                    if set(image)==set(edges):
                        vertex_group.add(tuple(edges.index(e) for e in image))
                assert vertex_group == set(automorphisms)
                key = min(tuple(a[j] for j in p) for p in vertex_group)
                points.append((gid,key,tuple(a),length))
                if length > 37:
                    assert edges == exceptional
                    if length==45:
                        assert not permits(days,a,37,4)
        # Disjoint cases by the first changed eligible coordinate.
        active = [j for j in I if a[j]<=length and a[j]<b[j]]
        for j in reversed(active):
            upper = [a[t] if t in active and t<j else b[t] for t in I]
            stack.append((a[:j]+[a[j]+1]+a[j+1:],upper))


exceptional = ((0,2),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4))
strict_lengths = []
graphs = types()
with open(source/'proof.txt','rt',encoding='ascii') as records:
    for gid, edges in enumerate(graphs, 1):
        check_graph(gid, edges, records)
    assert next(records, None) is None
assert [period[i] for i in range(1,8)] == [1,2,7,9,27,56,154]
assert count == Counter(boxes=67257, W=28340, B=26390, P=4772, M=6973, H=738, twins=5)
assert len(strict_lengths)==5
print('Strict bipartite faces', sorted(strict_lengths))
print('Connected graph counts', sorted(Counter(map(len,graphs)).items()))
print('Boxes and records', sorted(count.items()))
print('Maximum word lengths', sorted(period.items()))
print('M with at most one inactive coordinate',len(second),'largest second',max(second))
print('M above 21',len(points),'classes',len({(g,k) for g,k,_,_ in points}))
assert max(second)==19 and len(second)==3013
assert len(points)==30 and len({(g,k) for g,k,_,_ in points})==29
cases = sorted((t,a) for _,_,a,t in points if t>37)
assert cases == [(45,(2,11,3,4,8,5,6)), (47,(2,8,4,5,11,6,3))]
days = matchings(exceptional)
with (source/'witnesses.txt').open() as rows:
    for t, f in cases:
        for i in range(7):
            for op in ('D','C'):
                action,index,*masks = next(rows).split()
                assert action == op and int(index)==i
                word = list(map(int,masks))
                if op=='D':
                    check_word(days,word,f,omit=i)
                else:
                    check_word(days,word,f,False)
                    assert len(word) == t-(2 if f[i]==max(f) else 10)
                    assert word[len(word)//2] & (1<<i)
        print('Checked positive and negative tests at',t,f)
    assert next(rows,None) is None
