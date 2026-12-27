#!/usr/bin/env python3
"""Ground the component-restricted theory (BoundedLR_SCC.lean) and the slot theory
(BoundedLR_Slots.lean) to CNF and solve with pycosat.  Needs test_theory.py beside it.

  python3 ground.py check                    # random grammars against the evaluator
  python3 ground.py bench --length 4         # formula sizes and solve times
"""
import argparse, itertools, multiprocessing as mp, random, sys, time
import pycosat
from test_theory import F, evaluate, random_expr, show

FREE = '-'
S = ('nt', 0)          # start expression

class Grammar:
    def __init__(self, rules):
        self.rules, self.k = rules, len(rules)
        X = {}
        def add(e):
            if e in X: return
            X[e] = True
            if e[0] == 'nt': add(rules[e[1]])
            elif e[0] != 'chr':
                for x in e[1:]: add(x)
        add(S)
        for A, b in enumerate(rules):
            add(('nt', A)); add(b)
        self.X = list(X)
        # least nul and left-reachability R satisfying the closure conditions of `Cert`
        nul = {e: False for e in self.X}
        R = {e: set() for e in self.X}
        changed = True
        while changed:
            changed = False
            for e in self.X:
                t = e[0]
                if t in ('eps', 'star', 'not'): n = True
                elif t == 'chr': n = False
                elif t == 'nt': n = nul[rules[e[1]]]
                elif t == 'seq': n = nul[e[1]] and nul[e[2]]
                else: n = nul[e[1]] or nul[e[2]]
                r = set()
                if t == 'nt': r = {e[1]} | R[rules[e[1]]]
                elif t == 'seq': r = R[e[1]] | (R[e[2]] if nul[e[1]] else set())
                elif t == 'alt': r = R[e[1]] | R[e[2]]
                elif t in ('star', 'not'): r = set(R[e[1]])
                for Y in list(r):
                    r |= R[('nt', Y)]
                if n != nul[e] or r != R[e]:
                    nul[e], R[e], changed = n, r, True
        self.nul, self.R = nul, R
        self.reach = [R[('nt', A)] for A in range(self.k)]
        self.scc = {frozenset(B for B in self.reach[A] if A in self.reach[B])
                    for A in range(self.k)}

class CNF:
    def __init__(self, limit):
        self.ids, self.cls, self.limit = {}, [], limit
    def v(self, *key):
        n = self.ids.get(key)
        if n is None:
            n = self.ids[key] = len(self.ids) + 1
        return n
    def add(self, *lits):
        self.cls.append(lits)
        if len(self.cls) > self.limit:
            raise MemoryError
    def amo(self, xs):                     # pairwise, as in the theory's uniqueness clause
        for a, b in itertools.combinations(xs, 2):
            self.add(-a, -b)

def vals(i, n):
    return [F] + list(range(i, n + 1))

def better(v, w):
    return w != F and (v == F or v < w)

def char_clauses(c, e, i, ctx, n, w):
    """w is the input string, or None for an unknown input of length n."""
    yes = c.v('Val', e, i, ctx, i + 1) if i < n else None
    no = c.v('Val', e, i, ctx, F)
    if w is not None:
        c.add(yes if i < n and w[i] == e[1] else no)
    elif i == n:
        c.add(no)
    else:
        x = c.v('In', i, e[1])
        c.add(-x, yes); c.add(x, no)

def input_clauses(c, n, chars):
    for i in range(n):
        xs = [c.v('In', i, ch) for ch in chars]
        c.add(*xs); c.amo(xs)

def operator_clauses(c, e, i, ctx, empty, n, V):
    """seq, alt, star, not: identical in both theories up to what a context is."""
    t = e[0]
    for_vals = vals(i, n)
    a = e[1]
    if t == 'seq':
        b = e[2]
        c.add(-V(a, i, ctx, F), V(e, i, ctx, F))
        for x in vals(i, n):
            c.add(-V(a, i, ctx, i), -V(b, i, ctx, x), V(e, i, ctx, x))
        for j in range(i + 1, n + 1):
            for x in vals(j, n):
                c.add(-V(a, i, ctx, j), -V(b, j, empty, x), V(e, i, ctx, x))
    elif t == 'alt':
        for j in range(i, n + 1):
            c.add(-V(a, i, ctx, j), V(e, i, ctx, j))
        for x in for_vals:
            c.add(-V(a, i, ctx, F), -V(e[2], i, ctx, x), V(e, i, ctx, x))
    elif t == 'star':
        c.add(-V(a, i, ctx, F), V(e, i, ctx, i))
        c.add(-V(a, i, ctx, i), V(e, i, ctx, i))
        for j in range(i + 1, n + 1):
            for x in vals(j, n):
                c.add(-V(a, i, ctx, j), -V(e, j, empty, x), V(e, i, ctx, x))
    else:
        c.add(-V(a, i, ctx, F), V(e, i, ctx, i))
        for j in range(i, n + 1):
            c.add(-V(a, i, ctx, j), V(e, i, ctx, F))

# ---------------- component-restricted theory (Sat2) ----------------

def contexts(g, i, n):
    empty = (None,) * g.k
    out = {empty: True}
    for comp in g.scc:
        comp = sorted(comp)
        choices = []
        for A in comp:
            choices.append([None] + [v for v in vals(i, n) if v != i or g.nul[('nt', A)]])
        for combo in itertools.product(*choices):
            C = list(empty)
            for A, v in zip(comp, combo):
                C[A] = v
            out[tuple(C)] = True
    return list(out)

def ground_scc(g, n, w, chars='ab', limit=4_000_000):
    c = CNF(limit)
    empty = (None,) * g.k
    dom = [contexts(g, i, n) for i in range(n + 1)]
    V = lambda e, i, C, x: c.v('Val', e, i, C, x)
    if w is None:
        input_clauses(c, n, chars)
    for i in range(n + 1):
        legal = set(dom[i])
        for C in dom[i]:
            for e in g.X:
                t = e[0]
                c.amo([V(e, i, C, x) for x in vals(i, n)])
                if t == 'eps':
                    c.add(V(e, i, C, i))
                elif t == 'chr':
                    char_clauses(c, e, i, C, n, w)
                elif t == 'nt':
                    A = e[1]
                    D = tuple(v if X in g.reach[A] else None for X, v in enumerate(C))
                    if C[A] is not None:
                        c.add(V(e, i, C, C[A]))
                    elif D != C:                                    # lift
                        for x in vals(i, n):
                            c.add(-V(e, i, D, x), V(e, i, C, x))
                    else:                                           # start, grow, stop
                        cur = lambda h, x: c.v('Cur', A, i, C, h, x)
                        c.add(cur(0, F))
                        for v in vals(i, n):
                            Cv = C[:A] + (v,) + C[A + 1:]
                            if Cv not in legal:
                                continue
                            for x in vals(i, n):
                                body = V(g.rules[A], i, Cv, x)
                                for h in range(n + 3):
                                    if not better(v, x):
                                        c.add(-cur(h, v), -body, V(e, i, C, v))
                                    elif h < n + 2:
                                        c.add(-cur(h, v), -body, cur(h + 1, x))
                else:
                    operator_clauses(c, e, i, C, empty, n, V)
    return c, lambda x: V(S, 0, empty, x)

# ---------------- slot theory (Sat3), slots 0..K, slot 0 = empty context ----------------

def ground_slots(g, n, w, K, chars='ab', limit=4_000_000):
    c = CNF(limit)
    slots = range(K + 1)
    V = lambda e, i, p, x: c.v('Val', e, i, p, x)
    Seed = lambda i, p, X, u: c.v('Seed', i, p, X, u)
    Dem = lambda e, i, p: c.v('Dem', e, i, p)
    if w is None:
        input_clauses(c, n, chars)
    c.add(Dem(S, 0, 0))
    for i in range(n + 1):
        seedvals = [FREE] + vals(i, n)
        for X in range(g.k):
            c.add(Seed(i, 0, X, FREE))
        for p in slots:
            for X in range(g.k):
                c.amo([Seed(i, p, X, u) for u in seedvals])
            for e in g.X:
                t = e[0]
                c.amo([V(e, i, p, x) for x in vals(i, n)])
                d = -Dem(e, i, p)
                if t == 'eps':
                    c.add(V(e, i, p, i))
                elif t == 'chr':
                    char_clauses(c, e, i, p, n, w)
                elif t == 'nt':
                    A = e[1]
                    free = -Seed(i, p, A, FREE)
                    cur = lambda x: c.v('Cur', i, p, A, x)
                    c.add(d, free, cur(F))                                       # start
                    for v in vals(i, n):
                        c.add(-Seed(i, p, A, v), V(e, i, p, v))                  # hit
                        lad = lambda q: c.v('Lad', i, p, A, v, q)
                        kid = lambda q: c.v('Kid', i, p, A, v, q)
                        c.add(free, -cur(v), lad(K))                             # need
                        c.add(-lad(0), kid(0))
                        for q in range(K):
                            c.add(-lad(q), lad(q + 1))
                            c.add(-lad(q + 1), lad(q), kid(q + 1))
                        for q in slots:
                            c.add(-kid(q), Seed(i, q, A, v))
                            for X in range(g.k):
                                if X == A:
                                    continue
                                if X in g.reach[A]:
                                    for u in seedvals:
                                        c.add(-kid(q), -Seed(i, p, X, u), Seed(i, q, X, u))
                                else:
                                    c.add(-kid(q), Seed(i, q, X, FREE))
                            body = g.rules[A]
                            c.add(d, free, -cur(v), -kid(q), Dem(body, i, q))    # dem_call
                            for x in vals(i, n):
                                pre = (free, -cur(v), -kid(q), -V(body, i, q, x))
                                c.add(*pre, cur(x) if better(v, x) else V(e, i, p, v))
                else:
                    operator_clauses(c, e, i, p, 0, n, V)
                    a = e[1]
                    c.add(d, Dem(a, i, p))
                    if t == 'seq':
                        c.add(d, -V(a, i, p, i), Dem(e[2], i, p))
                        for j in range(i + 1, n + 1):
                            c.add(d, -V(a, i, p, j), Dem(e[2], j, 0))
                    elif t == 'alt':
                        c.add(d, -V(a, i, p, F), Dem(e[2], i, p))
                    elif t == 'star':
                        for j in range(i + 1, n + 1):
                            c.add(d, -V(a, i, p, j), Dem(e, j, 0))
    return c, lambda x: V(S, 0, 0, x)

# ---------------- how many slots evaluation needs ----------------

def needed_slots(g, w):
    """Max over positions of the distinct contexts visited (empty one included)."""
    n = len(w)
    used = [{()} for _ in range(n + 1)]
    memo = {}
    def ev(e, i, C):
        key = (e, i, C)
        if key in memo: return memo[key]
        t = e[0]
        if t == 'eps': r = i
        elif t == 'chr': r = i + 1 if i < n and w[i] == e[1] else F
        elif t == 'nt':
            A, d = e[1], dict(C)
            if A in d:
                r = d[A]
            else:
                base = [(X, v) for X, v in C if X in g.reach[A]]
                r = F
                while True:
                    child = tuple(sorted(base + [(A, r)]))
                    used[i].add(child)
                    x = ev(g.rules[A], i, child)
                    if not better(r, x): break
                    r = x
        else:
            a = ev(e[1], i, C)
            if t == 'seq':
                r = F if a == F else ev(e[2], i, C) if a == i else ev(e[2], a, ())
            elif t == 'alt': r = ev(e[2], i, C) if a == F else a
            elif t == 'not': r = i if a == F else F
            else: r = i if a == F or a == i else ev(e, a, ())
        memo[key] = r
        return r
    ev(S, 0, ())
    return max(len(u) for u in used)

# ---------------- commands ----------------

def is_sat(c, extra=()):
    return pycosat.solve(c.cls + [list(x) for x in extra]) != 'UNSAT'

def check(args):
    rng = random.Random(args.seed)
    chars = 'abcdefghijklmnopqrstuvwxyz'[:args.chars]
    done = {'scc': 0, 'slots': 0, 'unknown': 0, 'slots skipped': 0}
    for t in range(args.grammars):
        rules = [random_expr(rng, k, chars, args.depth)
                 for k in [rng.randint(1, args.nonterminals)] for _ in range(k)]
        g = Grammar(rules)
        n = rng.randint(0, args.max_len)
        w = ''.join(rng.choice(chars) for _ in range(n))
        want = evaluate(rules, w, 0, {}, S)
        def verify(label, c, q):
            ok = is_sat(c) and is_sat(c, [[q(want)]]) and not is_sat(c, [[-q(want)]])
            if not ok:
                sys.exit(f'MISMATCH {label}: w={w!r} want={want} rules={[show(r) for r in rules]}')
            done[label] += 1
        verify('scc', *ground_scc(g, n, w, chars))
        K = needed_slots(g, w) - 1
        if K <= args.max_slots:
            verify('slots', *ground_slots(g, n, w, K, chars))
        else:
            done['slots skipped'] += 1
        if t % 4 == 0:          # unknown input: SAT iff some string of length n matches fully
            want_sat = any(evaluate(rules, ''.join(s), 0, {}, S) == n
                           for s in itertools.product(chars, repeat=n))
            c, q = ground_scc(g, n, None, chars)
            if is_sat(c, [[q(n)]]) != want_sat:
                sys.exit(f'MISMATCH unknown input: n={n} rules={[show(r) for r in rules]}')
            done['unknown'] += 1
    print('all agree:', done)

def family(name, m):
    nt = lambda j: ('nt', j)
    a, b = ('chr', 'a'), ('chr', 'b')
    def alts(xs):
        e = xs[-1]
        for x in reversed(xs[:-1]): e = ('alt', x, e)
        return e
    if name == 'tower':
        return [alts([('seq', nt(i), a), nt(i + 1)]) for i in range(m)] + [b]
    if name == 'ring':
        return [alts([('seq', nt((i + 1) % m), a), b]) for i in range(m)]
    return [alts([('seq', nt(j), a) for j in range(m)] + [b]) for i in range(m)]

def worker(kind, rules, w, K, limit, queue):
    g = Grammar(rules)
    t0 = time.time()
    try:
        c, q = (ground_scc(g, len(w), w, limit=limit) if kind == 'scc'
                else ground_slots(g, len(w), w, K, limit=limit))
    except MemoryError:
        queue.put(f'more than {limit:,} clauses'); return
    t1 = time.time()
    res = 'SAT' if is_sat(c) else 'UNSAT'
    queue.put(f'{len(c.ids):>9,} vars {len(c.cls):>10,} clauses  ground {t1 - t0:5.1f}s  '
              f'solve {time.time() - t1:5.1f}s  {res}')

def run(kind, rules, w, K, args):
    queue = mp.Queue()
    p = mp.Process(target=worker, args=(kind, rules, w, K, args.limit, queue))
    p.start(); p.join(args.timeout)
    if p.is_alive():
        p.kill(); p.join(); return f'no answer in {args.timeout}s'
    return queue.get() if p.exitcode == 0 else 'crashed (out of memory?)'

def bench(args):
    w = 'b' + 'a' * (args.length - 1)
    for name in args.families:
        for m in range(1, args.max_m + 1):
            rules = family(name, m)
            need = needed_slots(Grammar(rules), w)
            print(f'{name} m={m}  input {w!r}  slots needed {need}', flush=True)
            print('   component  ', run('scc', rules, w, None, args), flush=True)
            print('   slots      ', run('slots', rules, w, need - 1, args), flush=True)
            if args.short and need > 1:
                print('   1 slot less', run('slots', rules, w, need - 2, args), flush=True)

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('check')
    c.add_argument('-k', '--nonterminals', type=int, default=2)
    c.add_argument('-c', '--chars', type=int, default=2)
    c.add_argument('-n', '--max-len', type=int, default=3)
    c.add_argument('--depth', type=int, default=2)
    c.add_argument('--grammars', type=int, default=600)
    c.add_argument('--max-slots', type=int, default=60)
    c.add_argument('--seed', type=int, default=0)
    b = sub.add_parser('bench')
    b.add_argument('--families', nargs='+', default=['tower', 'ring', 'dense'])
    b.add_argument('--max-m', type=int, default=3)
    b.add_argument('--length', type=int, default=4)
    b.add_argument('--timeout', type=int, default=60)
    b.add_argument('--limit', type=int, default=4_000_000, help='clause cap')
    b.add_argument('--short', action='store_true', help='also try one slot too few')
    args = ap.parse_args()
    (check if args.cmd == 'check' else bench)(args)

if __name__ == '__main__':
    main()
