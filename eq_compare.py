#!/usr/bin/env python3
"""ground_bits comparison plus equality atoms between corresponding cells.
  eq(x1,x2)            -> x1 and x2 have the same value
  eq(all children)     -> eq(x1,x2)      (same operator, same function of the children)
With --lemmas, equalities of nonterminal cells that congruence cannot give are tried
one at a time, from the end of the input backwards, and added when proved.
These clauses are not covered by the Lean proofs.  Same arguments as ground_bits compare."""
import argparse, sys, time, multiprocessing as mp
from pysat.solvers import Solver
from ground_bits import Bits, load
from ground_sharp import Grammar, alphabet_of
import python_peg

def add_equalities(b, names):
    """names[g] = nonterminal names of grammar g.  Returns {key1: (key2, eq var, has rule)}"""
    memo = {}
    def sig(g, x):
        if (g, x) not in memo:
            e = b.gs[g].node[x]; t = e[0]
            if t == 'nt': memo[g, x] = ('nt', names[g][e[1]])
            elif t in ('tok', 'lit', 'chr', 'eps'): memo[g, x] = e
            else: memo[g, x] = (t,) + tuple(sig(g, c) for c in e[1:])
        return memo[g, x]
    ctx = lambda g, C: tuple((names[g][A], v) for A, v in C)
    cells = [k for k in b.done if len(k) == 4 and isinstance(k[0], int)]
    second = {(sig(g, x), i, ctx(g, C)): (g, x, i, C) for g, x, i, C in cells if g == 1}
    pair = {}
    for k in cells:
        g, x, i, C = k
        if g == 0:
            other = second.get((sig(0, x), i, ctx(0, C)))
            if other: pair[k] = (other, b.fresh())
    out = {}
    for k1, (k2, e) in pair.items():
        for name in ('m', 'f'):
            p, q = b.var(name, k1), b.var(name, k2)
            b.add([-e, -p, q]); b.add([-e, p, -q])
        for l in range(b.L):
            p, q = b.var('bit', k1, l), b.var('bit', k2, l)
            m = b.var('m', k1)
            b.add([-e, -m, -p, q]); b.add([-e, -m, p, -q])
        need = children(b, names, k1, k2)
        if need is not None and all(c1 in pair and pair[c1][0] == c2 for c1, c2 in need):
            b.add([-pair[c1][1] for c1, _ in need] + [e])
            out[k1] = (k2, e, True)
        else:
            out[k1] = (k2, e, False)
    return out

def children(b, names, k1, k2):
    """pairs of cells that determine both values, or None if the two differ in kind"""
    g1, x1, i, C1 = k1
    g2, x2, _, C2 = k2
    G1, G2 = b.gs[g1], b.gs[g2]
    e1, e2 = G1.node[x1], G2.node[x2]
    t = e1[0]
    cell = lambda g, x, C: (g, x, i, b.cut(g, x, C))
    def both(a1, a2):                      # child at the same position
        return (cell(g1, a1, C1), cell(g2, a2, C2))
    def ends(y1, y2):                      # results both sides could produce
        return [v for v in b.may.get(y1, ()) if v in b.may.get(y2, ())]
    if t in ('eps', 'chr', 'tok', 'lit'):
        return []
    if t == 'nt':
        A1, A2 = e1[1], e2[1]
        if A1 in dict(C1): return []
        D1, D2 = b.cut(g1, x1, C1), b.cut(g2, x2, C2)
        cur1 = b.may.get(('cur', g1, A1, i, D1))
        cur2 = b.may.get(('cur', g2, A2, i, D2))
        if (cur1 is None) != (cur2 is None): return None
        if cur1 is None: return None
        out = []
        for v in cur1:
            if v not in cur2: continue
            E1 = tuple(sorted(D1 + ((A1, v),), key=lambda p: p[0]))
            E2 = tuple(sorted(D2 + ((A2, v),), key=lambda p: p[0]))
            out.append((cell(g1, G1.body[A1], E1), cell(g2, G2.body[A2], E2)))
        return out
    a1, a2 = e1[1], e2[1]
    if t == 'seq':
        n1 = G1.node[a1]
        if n1[0] == 'nt' and n1[1] in dict(C1):
            v = dict(C1)[n1[1]]
            if v == 'F': return []
            if v == i: return [both(e1[2], e2[2])]
            return [((g1, e1[2], v, ()), (g2, e2[2], v, ()))]
        y = both(a1, a2)
        out = [y]
        for v in ends(*y):
            if v == 'F': continue
            out.append(both(e1[2], e2[2]) if v == i else ((g1, e1[2], v, ()), (g2, e2[2], v, ())))
        return out
    y = both(a1, a2)
    if t == 'alt':
        out = [y]
        if 'F' in b.may.get(y[0], ()) and 'F' in b.may.get(y[1], ()):
            out.append(both(e1[2], e2[2]))
        return out
    if t == 'not':
        return [y]
    return [y] + [((g1, x1, v, ()), (g2, x2, v, ())) for v in ends(*y) if v != 'F' and v != i]

def worker(first, second, rule, n, lemmas, q):
    sys.setrecursionlimit(100000)
    base = load(first, None)
    other = load(second, base)
    sigma = sorted(set(alphabet_of(base[1])) | set(alphabet_of(other[1])))
    t0 = time.time()
    b = Bits(n, alphabet=sigma, matches=python_peg.matches)
    roots = [b.root(Grammar(r, ('nt', names.index(rule)))) for names, r in (base, other)]
    b.run()
    a1, a2 = (b.accepts(r) for r in roots)
    b.add([a1, a2]); b.add([-a1, -a2])
    eqs = add_equalities(b, [base[0], other[0]])
    q.put(f'{len(b.cls):>10,} clauses, ground {time.time() - t0:5.1f}s')
    with Solver(name='cadical153', bootstrap_with=b.cls) as s:
        t1 = time.time()
        if lemmas:
            todo = [(k, e) for k, (_, e, rule_) in eqs.items()
                    if b.gs[0].node[k[1]][0] == 'nt' and not rule_]
            todo.sort(key=lambda p: -p[0][2])           # ends of the input first
            left, proved = todo, 0
            for budget in (200, 2000, 20000):
                progress = True
                while progress and left:                # repeat while anything new is proved
                    progress, rest = False, []
                    for k, e in left:
                        s.conf_budget(budget)
                        if s.solve_limited(assumptions=[-e]) is False:
                            s.add_clause([e]); proved += 1; progress = True
                        else:
                            rest.append((k, e))
                    left = rest
            q.put(f'lemmas {proved}/{len(todo)} in {time.time() - t1:.1f}s')
        t2 = time.time()
        res = 'differ' if s.solve() else 'no difference'
        q.put(f'solve {time.time() - t2:6.1f}s  {res}')

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('first'); ap.add_argument('second')
    ap.add_argument('--rule', default='file')
    ap.add_argument('-n', type=int, nargs='+', default=[4, 6, 8])
    ap.add_argument('--lemmas', action='store_true')
    ap.add_argument('--timeout', type=int, default=60)
    a = ap.parse_args()
    for n in a.n:
        q = mp.Queue()
        p = mp.Process(target=worker, args=(a.first, a.second, a.rule, n, a.lemmas, q))
        p.start(); p.join(a.timeout)
        dead = p.is_alive()
        p.kill(); p.join()
        parts = []
        while not q.empty(): parts.append(q.get())
        print(f'n={n:2}', ' | '.join(parts), f'| no answer in {a.timeout}s' if dead else '', flush=True)
        if dead: break

if __name__ == '__main__':
    main()
