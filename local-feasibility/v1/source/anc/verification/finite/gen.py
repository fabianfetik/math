"""Grow the connected input graphs up to isomorphism."""
from collections import defaultdict
from itertools import chain, combinations, permutations, product



def canonical(graph):
    # Every isomorphism maps a degree class onto the same degree class.
    groups = defaultdict(list)
    for v in set(chain.from_iterable(graph)):
        groups[sum(v in e for e in graph)].append(v)
    orderings = [permutations(groups[d]) for d in sorted(groups)]

    def code(order):
        number = {v: j for j, v in enumerate(chain.from_iterable(order))}
        return tuple(sorted(tuple(sorted((number[a], number[b]))) for a, b in graph))
    return min(map(code, product(*orderings)))


def grow(graphs):
    result = set()
    for graph in graphs:
        v = max(chain.from_iterable(graph))+1
        for edge in combinations(range(v+1), 2):
            if edge not in graph:
                result.add(canonical(graph+(edge,)))
    return result


def instances():
    graphs={((0,1),)}
    for size in range(1,8):
        if size>1: graphs=grow(graphs)
        for G in sorted(graphs):
            bip=any(all(((m>>a)^(m>>b))&1 for a,b in G) for m in range(256))
            A=[sum(1<<j for j,e in enumerate(G) if e!=f and set(e)&set(f)) for f in G]
            yield G,bip,A
