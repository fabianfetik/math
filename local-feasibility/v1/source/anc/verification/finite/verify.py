"""Replay a box certificate."""
from gen import instances
from itertools import permutations
from collections import Counter
from math import lcm
from pathlib import Path
from functools import cache

if not __debug__: raise RuntimeError("Enable assertions")
C = 48
U = 8*lcm(*range(2,C))
cost = [0,0] + [U//i for i in range(2,C)] + [1]
source = Path(__file__).resolve().parent
records = iter(open(source/'proof.txt','rt',encoding='ascii'))
counts = Counter()
longest = 0
peak = [0]*8
second = []
strict_lengths = []

special = {45:[2,11,3,4,8,5,6],47:[2,8,4,5,11,6,3]}
edges = ((0,2),(0,4),(1,3),(1,4),(2,3),(2,4),(3,4))
exceptions = []
def impossible(f,l,i):
    active = [j for j in I if f[j] <= l]
    @cache
    def legal(t,ages):
        if t==l: return True
        for m in days:
            if t==l//2 and not m>>i&1: continue
            b = tuple(0 if m>>j&1 else x+1 for j,x in zip(active,ages))
            if all(x<f[j] for j,x in zip(active,b)) and legal(t+1,b): return True
        return False
    assert not legal(0,(0,)*len(active)), (f,l,i)
    legal.cache_clear()

def box(a,h):
    global longest
    counts['boxes'] += 1
    while True:
        old = a[:],h[:]
        for i,j,r in order:
            a[j] = max(a[j],min(C,a[i]+r))
            if h[j]<C: h[i]=min(h[i],h[j]-r)
            if a[i]>h[i] or a[j]>h[j]: return
        for S,limit in tests:
            slack=limit-sum(cost[h[i]] for i in S)
            if slack<0: return
            for i in S:
                while cost[a[i]]>slack+cost[h[i]]: a[i]+=1
        if old==(a,h): break
    op,*args=next(records).split()
    counts[op]+=1
    data=list(map(int,args))
    if op=='W':
        assert data and set(data)<=set(days)
        longest=max(longest,len(data))
        peak[n]=max(peak[n],len(data))
        for i in I:
            hits=[t for t,m in enumerate(data) if m>>i&1]
            assert hits and max(y-x for x,y in zip(hits,hits[1:]+[hits[0]+len(data)]))<=a[i]
        return
    if op=='B':
        i,x=data
        assert i in I and a[i]<=x<h[i]
        b=a[:]; b[i]=x+1
        box(b,h[:])
        h[i]=x
        box(a,h)
        return
    l,i,*extra=data
    assert l%2 and 1<=l<C
    counts[op,l]+=1
    if op=='H':
        assert i in I and any(j!=i and h[j]>l for j in I)
        impossible(h,l,i)
        return
    if op=='P':
        j,=extra
        assert i in I and j in I and i!=j
        b=a[:]; b[j]=C
        impossible(b,l,i)
    else:
        assert op=='M' and l<=Z
        if n>=2 and sorted(a)[-2]<=l:
            second.append(sorted(a)[-2])
            if bip:
                # The free coordinate can increase to h. Omit capped rates.
                top = [a[j] if a[j]<=l else h[j] for j in I]
                if all(6*sum(cost[t] for t,e in zip(top,G) if v in e and t<C)<5*U
                       for v in set().union(*G)):
                    strict_lengths.append(l)
                    assert l<=7
        if l>37:
            assert G==edges and a==special[l] and max(a)<=l
            exceptions.append(l)
            print("exception",graph,l,i,A,a,h)
            if l==45: impossible(a,37,4)
        for j in I:
            if a[j]==max(a): impossible(a,l,j)
        if l>L:
            assert i in I
            impossible(a,L,i)
    for j in I:
        if a[j]<=l and a[j]<h[j]:
            b=a[:]; b[j]+=1
            box(b,h[:])
            h[j]=a[j]

for graph,(G,bip,A) in enumerate(instances(),1):
    n=len(G)
    I=range(n)
    if len(set(A))<n: continue
    assert next(records).split()==['G',str(graph)]
    Z,L=(5,5) if n<=5 else {(7,0):(47,39),(7,1):(21,21),(6,0):(11,11),(6,1):(9,9)}[n,bip]
    order={(i,j,1) for i in I for j in I if i!=j and not A[i]&~A[j]}
    for p in permutations(I):
        if all(((A[i]>>j)^(A[p[i]]>>p[j]))&1==0 for i in I for j in range(i)):
            for i in I:
                if i!=p[i]:
                    order.add((i,p[i],0))
                    break
    sets={m:[i for i in I if m>>i&1] for m in range(1,1<<n)}
    independent=[m for m,S in sets.items() if not any(A[i]&m for i in S)]
    days=[m for m in independent if not any(m!=d and not m&~d for d in independent)]
    tests=[]
    for m,S in sets.items():
        rank=max((m&d).bit_count() for d in days)
        if rank==1 and not any(all(A[i]>>j&1 for i in S) for j in I) or rank==2 and len(S)>=5:
            tests.append((S,rank*5*U//6))
    box([2]*n,[C]*n)

assert next(records,None) is None
assert len(strict_lengths)==5
print("Strict bipartite faces:",sorted(strict_lengths))
assert sorted(exceptions)==[45,47]
assert graph==131 and peak[1:]==[1,2,7,9,27,56,154]
assert len(second)==3013 and max(second)==19
assert [counts[k] for k in ('boxes','W','B','H','P','M')]==[67257,28340,26390,738,4772,6973]
print('Graphs, boxes and words:',graph,counts['boxes'],counts['W'])
print('B, H, P, M:',*[counts[k] for k in 'BHPM'])
print('Maximum word lengths:',peak[1:])
print('M with at most one inactive coordinate:',len(second),'largest second',max(second))

# Positive checks for the two exceptions. Each bit denotes one edge.
rows=iter((source/'witnesses.txt').open(encoding='ascii'))
D=[5,6,9,18,24,36,65]
def matching(m):
    return 0<m<128 and len(set(v for i,e in enumerate(edges) if m>>i&1 for v in e))==2*m.bit_count()
assert all(matching(m) for m in D)
for l,weights in [(45,[331,21,549,219,111,528,440]), (47,[21,199,419,131,109,440,880])]:
    f=special[l]
    assert sum(weights)==2199
    for i in range(7):
        assert f[i]*sum(w for m,w in zip(D,weights) if m>>i&1)==2640
        for action in ['D','C']:
            tag,idx,*items=next(rows).split()
            w=list(map(int,items))
            assert tag==action and int(idx)==i and w and all(map(matching,w))
            if tag=='C':
                assert len(w)==(l-2 if f[i]==11 else l-10) and w[len(w)//2]>>i&1
            for j,d in enumerate(f):
                if tag=='D' and i==j: continue
                for t in range(len(w) if tag=='D' else len(w)-d+1):
                    assert any(w[(t+k)%len(w)]>>j&1 for k in range(d))
assert next(rows,None) is None
print("Verified both exceptional instances, all deletions, covers and positive centres.")
