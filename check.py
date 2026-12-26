"""Independent finite checks. Python 3.10+, standard library only.

A signal is two bit sets over the ternary cube (certainly 1, possibly 1).
The enumerator never differentiates a circuit. It builds full ternary gates.
"""
from itertools import combinations, product
from functools import lru_cache


def bit(t, i):
    return (t >> i) & 1


def pack(xs):
    return sum(int(b) << i for i, b in enumerate(xs))


class Cube:
    def __init__(self, n):
        self.n = n
        self.words = range(1 << n)
        self.full = (1 << len(self.words)) - 1
        self.rows = list(product((0, 1, 2), repeat=n))
        self.mask = (1 << len(self.rows)) - 1
        self.subcubes = [pack(all(d == 2 or d == bit(x, i)
                                  for i, d in enumerate(row))
                              for x in self.words) for row in self.rows]
        self.extension = {}
        self.var = [pack(bit(x, i) for x in self.words) for i in range(n)]
        self.inputs = [self.extend(t) for t in self.var]
        self.funcs = range(1, self.full)

    def extend(self, t):
        if t not in self.extension:
            self.extension[t] = (pack((s & t) == s for s in self.subcubes),
                                 pack(bool(s & t) for s in self.subcubes))
        return self.extension[t]

    def negate(self, s):
        return self.mask ^ s[1], self.mask ^ s[0]

    @lru_cache(None)
    def derivative(self, t, x):
        return pack(any(bit(t, y) != bit(t, x) and (x ^ y) & ~m == 0
                        for y in self.words) for m in self.words)

    def orientations(self, t):
        # Enumerate the signed cube orders directly by their directed edges.
        def good(p):
            return all(bit(t, v ^ p) <= bit(t, (v | (1 << i)) ^ p)
                       for v in self.words for i in range(self.n)
                       if not bit(v, i))
        return {p for p in self.words if good(p)}


def networks(cube, kind, free, cap):
    """Enumerate sets of available wires in increasing cost.

    Discard duplicate values, which can use the earlier wire. With free NOT,
    always include complements. Start with every input subset when charged.
    """
    mono = kind == 'M'
    neg = cube.negate
    queue = [set() for _ in range(cap + 1)]
    if free:
        start = cube.inputs if mono else cube.inputs + list(map(neg, cube.inputs))
        queue[0].add(frozenset(start))
    else:
        for i in range(1, cube.n + 1):
            queue[i].update(map(frozenset, combinations(cube.inputs, i)))
    b = 1 if free else 3
    for cost, layer in enumerate(queue):
        for S in layer:
            yield cost, S
            if not mono and not free and cost + 2 <= cap:
                for q in S:
                    if neg(q) not in S:
                        queue[cost + 2].add(S.union((neg(q),)))
            if cost + b > cap:
                continue
            for (a, b1), (c, d) in combinations(S, 2):
                for w in ((a & c, b1 & d), (a | c, b1 | d)):
                    if w not in S:
                        add = (w, neg(w)) if free and not mono else (w,)
                        queue[cost + b].add(S.union(add))
        layer.clear()


def costs(c, kind, free, cap, targets):
    costs = {}
    for price, S in networks(c, kind, free, cap):
        for wire in S:
            if wire in targets:
                costs.setdefault(targets[wire], price)
    return costs


def singles(n, free):
    c = Cube(n)
    derivatives = {c.derivative(t, x) for t in c.funcs for x in c.words}
    # Four binary gates suffice for all monotone functions on three variables.
    dc = costs(c, 'M', free, 4 if free else 15, {c.extend(d): d for d in derivatives})
    assert dc.keys() == derivatives
    hc = costs(c, 'H', free, max(dc.values()), {c.extend(t): t for t in c.funcs})
    if n == 1 and not free:
        # Check the sharp cost independently even though it exceeds max M.
        neg = c.full ^ c.var[0]
        assert costs(c, 'H', False, 3, {c.extend(neg): neg})[neg] == 3
        assert set(dc.values()) == {1}
    total = hits = attained = 0
    for t in c.funcs:
        signs = c.orientations(t)
        count = 0
        for x in c.words:
            v = dc[c.derivative(t, x)]
            u = hc.get(t, max(dc.values()) + 1)
            # If absent the actual cost exceeds *every* derivative budget.
            assert v <= u
            expected = (free or 0 in signs) and (x in signs or (x ^ (len(c.words)-1)) in signs)
            assert (u == v) == expected, (n, free, t, x, u, v)
            count += u == v
            total += 1
        attained += count > 0
        hits += count
    print(f"n={n} {'free' if free else 'paid'}  tight bases {hits}/{total}"
          f"  functions attaining equality {attained}/{len(c.funcs)}")


def shared():
    # Enumerate every nonempty output set of nonconstant 2-input functions.
    c = Cube(2)
    ids = list(c.funcs)
    mono = list({c.derivative(t, x) for t in ids for x in c.words})

    def table(kind, items):
        out = {}
        for price, S in networks(c, kind, True, 2):
            mask = pack(c.extend(t) in S for t in items)
            j = mask
            while j:
                out.setdefault(j, price)
                j = (j - 1) & mask
        return out

    h, m = table('H', ids), table('M', mono)
    good = []
    for t in ids:
        signs = c.orientations(t)
        good.append(signs | {x ^ 3 for x in signs})
    hits = 0
    for subset in range(1, 1 << len(ids)):
        chosen = [i for i in range(len(ids)) if bit(subset, i)]
        for x in c.words:
            derivatives = {c.derivative(ids[i], x) for i in chosen}
            dmask = pack(t in derivatives for t in mono)
            a, b = h.get(subset, 3), m[dmask]
            assert a >= b and (a == b) == all(x in good[i] for i in chosen)
            hits += a == b
    print(f"shared n=2  tight bases {hits}/{4*((1<<len(ids))-1)}")


def graphs():
    # Direct truth-table check of lower and upper witnesses, independent of
    # the symbolic classification into crossing and noncrossing edges.
    total = 0
    for n in range(2, 6):
        c = Cube(n)
        edges = list(combinations(range(n), 2))
        out = [c.var[i] & ~c.var[j] for i, j in edges]
        literals = set(c.var) | {v ^ c.full for v in c.var}
        classes = {min(t, t ^ c.full) for t in out}
        assert not literals.intersection(out) and len(classes) == len(edges)
        for t, (i, j) in zip(out, edges):
            a, b = c.inputs[i], c.negate(c.inputs[j])
            assert c.extend(t) == (a[0] & b[0], a[1] & b[1])
        one_gate = {a & b for a, b in combinations(c.var, 2)}
        one_gate.update(a | b for a, b in combinations(c.var, 2))
        for x in c.words:
            d = [c.derivative(t, x) for t in out]
            cut = pack(bit(x, i) != bit(x, j) for i, j in edges)
            for subset in range(1 << len(edges)):
                distinct = {v for i, v in enumerate(d) if bit(subset, i)} - set(c.var)
                assert distinct <= one_gate and len(distinct) == (cut & subset).bit_count()
                total += 1
    print(f"graph/base pairs {total}  (2 through 5 vertices)")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions must be enabled')
    for n in range(1, 4):
        for free in (False, True):
            singles(n, free)
    shared()
    graphs()

