"""Small-graph diagnostics for the four tests. No output is consumed by Lean."""
from itertools import combinations
import argparse
import json
from pathlib import Path


def ids(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def inspect(n, edges):
    if not isinstance(n, int) or not 1 <= n <= 20:
        raise ValueError("This exhaustive diagnostic accepts 1 to 20 vertices")
    adj = [0]*n
    for x, y in edges:
        if not (0 <= x < n and 0 <= y < n) or x == y or adj[x] >> y & 1:
            raise ValueError("Use each simple undirected edge exactly once")
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    full = (1 << n)-1
    size = [x.bit_count() for x in range(full+1)]
    inside = [0]*(full+1)
    route_fail = density_fail = None
    for u in range(1, full+1):
        bit = u & -u
        inside[u] = inside[u-bit] + size[adj[bit.bit_length()-1] & (u-bit)]
        if not route_fail:
            # Direct edges and disjoint pairs of incident edges at outside vertices.
            k = inside[u]+sum(size[adj[v] & u]//2 for v in ids(full ^ u))
            if k >= 2*size[u]:
                route_fail = dict(poles=list(ids(u)), count=k)
        if not density_fail and 2*(inside[u]+1) > 3*size[u]:
            density_fail = dict(vertices=list(ids(u)), count=inside[u])

    def forest(t):
        while t:
            leaf = next((i for i in ids(t) if size[adj[i] & t] <= 1), None)
            if leaf is None:
                return False
            t ^= 1 << leaf
        return True

    def works(q):
        return (inside[q] <= 1 and all(size[d & q] <= 1 for d in adj)
                and forest(full ^ q))

    cut = next((list(ids(q)) for q in range(full+1) if works(q)), None)
    order = sorted(range(1, full+1), key=lambda t: (3*size[t]-2*inside[t], size[t]))

    def passes(r):
        for t in order:
            q = t & r
            if (inside[t] > size[t]+inside[q] or inside[q] > max(0, size[q]-1)
                    or inside[t]+size[q]+1 > 2*size[t]):
                return False
        return True

    marked = None if density_fail else next(
        (list(ids(r)) for r in range(full+1) if passes(r)), None)
    return dict(n=n, edges=inside[full], cyclic=not forest(full), Q=cut,
                route_failure=route_fail, density_failure=density_fail, marked=marked)


def triangles(*blocks):
    return sorted({tuple(sorted(e)) for t in blocks for e in combinations(t, 2)})


def diamond(i):
    return [(i+x, i+y) for x, y in ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3))]


def examples():
    d = diamond(0)
    tri = triangles((0, 1, 2), (2, 3, 4), (4, 5, 6))
    both = d + diamond(4)
    chain = both + diamond(8)
    fan = chain + [(2, 4), (3, 8)]
    d8 = triangles((0, 1, 2), (0, 3, 4), (5, 6, 7))+[(0, 5)]
    return {
        "one diamond": (4, d),
        "K2,4": (6, [(x,y) for x in (0,1) for y in range(2,6)]),
        "three loose triangles": (7, tri),
        "four loose triangles": (9, tri+triangles((6, 7, 8))),
        "two diamonds sharing a spine endpoint": (7, d+[(0,4),(0,5),(0,6),(4,5),(4,6)]),
        "two disjoint diamonds": (8, both),
        "two diamonds with a bridge": (8, both+[(2,4)]),
        "D8": (8, d8),
        "D8 plus D8": (16, d8+[(x+8,y+8) for x,y in d8]),
        "same page": (12, chain+[(2,4),(2,8)]),
        "spine and page": (12, chain+[(0,4),(2,8)]),
        "opposite pages": (12, fan),
        "opposite pages plus tree at a spare spine": (14, fan+[(1,12),(12,13)]),
        "opposite pages plus disjoint triangle": (15, fan+triangles((12,13,14))),
        "opposite pages plus diamond": (16, fan+diamond(12)),
    }


def run_suite():
    data = {name: inspect(n, e) for name,(n,e) in examples().items()}
    for name, r in data.items():
        if name.startswith("opposite pages"):
            assert r["cyclic"] and r["Q"] is not None
            assert not r["route_failure"] and not r["density_failure"]
            assert r["marked"] is None
    assert data["K2,4"]["route_failure"]["count"] == 4
    assert data["three loose triangles"]["Q"] is None
    assert data["two diamonds sharing a spine endpoint"]["density_failure"]
    assert data["D8"]["Q"] and data["D8 plus D8"]["Q"] is None
    for name in ("same page", "spine and page", "two diamonds with a bridge"):
        assert data[name]["marked"] is not None
    return data


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", nargs="?", type=Path,
                     help='JSON file of the form {"n":3,"edges":[[0,1],[0,2],[1,2]]}')
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if args.input:
        out = inspect(**json.loads(args.input.read_text(encoding="utf-8")))
    else:
        out = run_suite()
    if args.check:
        assert out == json.loads((Path(__file__).parent/"verification/examples.json").read_text("utf-8"))
        print("PASS", len(out), "diagnostic cases")
    else:
        print(json.dumps(out, indent=2))
