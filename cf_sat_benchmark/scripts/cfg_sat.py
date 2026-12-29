#!/usr/bin/env python3
"""Bounded CFG problems by SAT (clauses of CFG.lean), incremental in the length.
  pip install python-sat
  python3 cfg_sat.py check
  python3 cfg_sat.py equiv g.cfg h.cfg -k 12     (also: include, intersect, universal g.cfg)
Grammar file: one rule per line, first left side is the start symbol:
  S -> '(' S ')' S |            # an empty alternative is epsilon
"""
import argparse, itertools, random, re, sys
from pysat.solvers import Solver

def read(path):
    rules, start = {}, None
    for line in open(path, encoding='utf-8'):
        toks = re.findall(r"'[^']'|->|\||#.*|[^\s|]+", line)
        toks = [t for t in toks if not t.startswith('#')]
        if not toks: continue
        lhs, arrow, *rhs = toks
        assert arrow == '->', line
        start = start or lhs
        alts = [[]]
        for t in rhs:
            if t == '|': alts.append([])
            else: alts[-1].append(('t', t[1]) if t[0] == "'" else ('n', t))
        rules.setdefault(lhs, []).extend(alts)
    for alts in list(rules.values()):
        for a in alts:
            for kind, s in a:
                if kind == 'n': rules.setdefault(s, [])
    return rules, start

def fixpoint_nullable(rules):
    nul = set()
    while True:
        new = {A for A, alts in rules.items() if any(all(k == 'n' and s in nul for k, s in a) for a in alts)}
        if new == nul: return nul
        nul = new

class Grammar:
    """Binary normal form with Step-cycles merged (Lemma 1 of the paper)."""
    def __init__(self, rules, start):
        two, fresh = {A: [] for A in rules}, itertools.count()
        def nt(sym):
            kind, s = sym
            if kind == 'n': return s
            two.setdefault(('t', s), [[('t', s)]])
            return ('t', s)
        for A, alts in rules.items():
            for a in alts:
                if len(a) <= 1: two[A].append(list(a)); continue
                head, xs = A, [nt(x) for x in a]
                while len(xs) > 2:
                    new = ('b', next(fresh)); two[new] = []
                    two[head].append([('n', xs[0]), ('n', new)])
                    head, xs = new, xs[1:]
                two[head].append([('n', xs[0]), ('n', xs[1])])
        nul = fixpoint_nullable(two)
        def steps(a):
            if len(a) == 1 and a[0][0] == 'n': yield a[0][1]
            if len(a) == 2:
                if a[1][1] in nul: yield a[0][1]
                if a[0][1] in nul: yield a[1][1]
        succ = {A: {B for a in alts for B in steps(a)} for A, alts in two.items()}
        reach = {}
        for A in two:
            seen, todo = set(), [A]
            while todo:
                for B in succ[todo.pop()]:
                    if B not in seen: seen.add(B); todo.append(B)
            reach[A] = seen
        rep = {}
        for A in two:
            if A not in rep:
                for B in [A] + [B for B in reach[A] if A in reach[B]]:
                    rep[B] = A
        self.N = list(dict.fromkeys(rep.values()))
        self.term = {A: set() for A in self.N}
        self.bin = {A: set() for A in self.N}
        self.step = {A: set() for A in self.N}
        for A, alts in two.items():
            R = rep[A]
            for a in alts:
                if len(a) == 1 and a[0][0] == 't': self.term[R].add(a[0][1])
                if len(a) == 2: self.bin[R].add((rep[a[0][1]], rep[a[1][1]]))
                for B in steps(a):
                    if rep[B] != R: self.step[R].add(rep[B])
        self.start, self.nullable = rep[start], start in nul
        self.alphabet = {c for s in self.term.values() for c in s}
        state = {}
        def acyclic(A):
            state[A] = 1
            for B in self.step[A]:
                assert state.get(B) != 1, 'Step cycle left'
                if B not in state: acyclic(B)
            state[A] = 2
        for A in self.N:
            if A not in state: acyclic(A)

class Encoding:
    """Columns j = 1, 2, ... are added one at a time; no clause depends on n."""
    def __init__(self, chars, grammars, halves):
        self.chars, self.gs, self.halves = sorted(chars), grammars, halves
        self.ids, self.n, self.clauses = {}, 0, 0
        self.s = Solver(name='cadical153')
    def v(self, *k):
        x = self.ids.get(k)
        if x is None: x = self.ids[k] = len(self.ids) + 1
        return x
    def add(self, c):
        self.s.add_clause(c); self.clauses += 1
    def grow(self):
        self.n += 1
        j = self.n
        xs = [self.v('In', j - 1, c) for c in self.chars]
        self.add(xs)
        for a, b in itertools.combinations(xs, 2): self.add([-a, -b])
        for i in range(j - 1, -1, -1):
            for g, (G, (fwd, sup)) in enumerate(zip(self.gs, self.halves)):
                D = lambda A, a=i, b=j: self.v('D', g, A, a, b)
                for A in G.N:
                    alts = []                       # each: list of literals it needs
                    if j == i + 1:
                        alts += [[self.v('In', i, c)] for c in sorted(G.term[A])]
                    alts += [[D(B)] for B in G.step[A]]
                    alts += [[D(B, i, x), D(C, x, j)] for B, C in G.bin[A] for x in range(i + 1, j)]
                    if fwd:
                        for need in alts:
                            self.add([-l for l in need] + [D(A)])
                    if sup:
                        P = [self.v('P', g, A, i, j, m) for m in range(len(alts) + 1)]
                        self.add([-P[0]])
                        self.add([-D(A), P[-1]])
                        for m, need in enumerate(alts, 1):
                            for l in need:
                                self.add([-P[m], P[m - 1], l])
    def start(self, g):
        return self.v('D', g, self.gs[g].start, 0, self.n)
    def solve(self, assumptions):
        if not self.s.solve(assumptions=assumptions): return None
        model = set(x for x in self.s.get_model() if x > 0)
        return ''.join(next(c for c in self.chars if self.v('In', i, c) in model) for i in range(self.n))

PROBLEMS = {                       # halves (forward, support) per grammar, and queries
    'universal': ([(True, False)], lambda e: [[-e.start(0)]]),
    'include':   ([(False, True), (True, False)], lambda e: [[e.start(0), -e.start(1)]]),
    'intersect': ([(False, True), (False, True)], lambda e: [[e.start(0), e.start(1)]]),
    'equiv':     ([(True, True), (True, True)],
                  lambda e: [[e.start(0), -e.start(1)], [-e.start(0), e.start(1)]]),
}

def search(problem, grammars, chars, k):
    """Yields, for n = 0..k, a witness of length n or None."""
    halves, queries = PROBLEMS[problem]
    e = Encoding(chars, grammars, halves)
    a = [g.nullable for g in grammars]
    empty = {'universal': lambda: not a[0], 'include': lambda: a[0] and not a[1],
             'intersect': lambda: a[0] and a[1], 'equiv': lambda: a[0] != a[1]}[problem]()
    yield ('' if empty else None), e
    for n in range(1, k + 1):
        e.grow()
        w = None
        for q in queries(e):
            w = e.solve(q)
            if w is not None: break
        yield w, e

# ---- independent reference: fixpoint over the ORIGINAL rules ----
def member(rules, start, w):
    n = len(w)
    have = set()
    def seq(a, i, j):
        ends = {i}
        for kind, s in a:
            if kind == 't': ends = {e + 1 for e in ends if e < j and w[e] == s}
            else: ends = {f for e in ends for f in range(e, j + 1) if (s, e, f) in have}
        return j in ends
    while True:
        new = {(A, i, j) for A, alts in rules.items() for i in range(n + 1) for j in range(i, n + 1)
               if (A, i, j) not in have and any(seq(a, i, j) for a in alts)}
        if not new: return (start, 0, n) in have
        have |= new

def random_rules(rng):
    N = 'SAB'[:rng.randint(1, 3)]
    sym = lambda: ('t', rng.choice('ab')) if rng.random() < .45 else ('n', rng.choice(N))
    return {A: [[sym() for _ in range(rng.choice([0, 1, 1, 2, 2, 3]))] for _ in range(rng.randint(1, 3))]
            for A in N}, 'S'

def check(args):
    rng = random.Random(args.seed)
    for t in range(args.trials):
        problem = rng.choice(list(PROBLEMS))
        raw = [random_rules(rng) for _ in PROBLEMS[problem][0]]
        gs = [Grammar(*r) for r in raw]
        bad = {'universal': lambda m: not m[0], 'include': lambda m: m[0] and not m[1],
               'intersect': lambda m: m[0] and m[1], 'equiv': lambda m: m[0] != m[1]}[problem]
        for n, (got, _) in enumerate(search(problem, gs, 'ab', args.k)):
            words = [''.join(u) for u in itertools.product('ab', repeat=n)]
            good = [u for u in words if bad([member(*r, u) for r in raw])]
            if (got is None) != (not good) or got is not None and got not in good:
                sys.exit(f'MISMATCH {problem} n={n} got={got!r} expected={good} rules={raw}')
    print(f'all agree: {args.trials} random problems, lengths 0..{args.k}')

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('problem', choices=['check', *PROBLEMS])
    ap.add_argument('grammars', nargs='*')
    ap.add_argument('-k', type=int)
    ap.add_argument('--trials', type=int, default=1500)
    ap.add_argument('--seed', type=int, default=0)
    args = ap.parse_args()
    if args.problem == 'check':
        args.k = args.k or 5
        return check(args)
    need = len(PROBLEMS[args.problem][0])
    if len(args.grammars) != need: ap.error(f'{args.problem} takes {need} grammar file(s)')
    gs = [Grammar(*read(p)) for p in args.grammars]
    chars = set().union(*(g.alphabet for g in gs)) or {'a'}
    for n, (w, e) in enumerate(search(args.problem, gs, chars, args.k or 10)):
        if w is not None:
            print(f'witness of length {n}: {w!r}   ({e.clauses:,} clauses)'); return
    print(f'no witness up to length {n}   ({e.clauses:,} clauses)')

if __name__ == '__main__':
    main()
