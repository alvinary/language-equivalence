#!/usr/bin/env python3
"""Ground the theory of BoundedLR_Sharp.lean, clause by clause, and solve with pysat.

Only atoms that some derivation can reach are created (the `m` of `sharp_iff_paper`).
Needs test_theory.py and python_peg.py beside it;  pip install python-sat pegen

  python3 ground_sharp.py check
  python3 ground_sharp.py python python.gram file1.py ...      # known input
  python3 ground_sharp.py solve  python.gram -n 12 --need for +  # unknown input
"""
import argparse, itertools, keyword, random, sys, time
from collections import deque
from pysat.solvers import Solver
from test_theory import F, evaluate, random_expr, show
import python_peg

class Grammar:
    def __init__(self, rules, start=('nt', 0)):
        ids, node = {}, []
        def intern(e):
            if e[0] in ('seq', 'alt'):   n = (e[0], intern(e[1]), intern(e[2]))
            elif e[0] in ('star', 'not'): n = (e[0], intern(e[1]))
            else: n = e
            if n not in ids:
                ids[n] = len(node); node.append(n)
            return ids[n]
        self.body = [intern(b) for b in rules]
        self.start = intern(start)
        self.node = node
        nul = [False] * len(node)
        changed = True
        while changed:
            changed = False
            for x, e in enumerate(node):
                t = e[0]
                n = (t in ('eps', 'star', 'not')
                     or t == 'nt' and nul[self.body[e[1]]]
                     or t == 'seq' and nul[e[1]] and nul[e[2]]
                     or t == 'alt' and (nul[e[1]] or nul[e[2]]))
                if n and not nul[x]:
                    nul[x] = changed = True
        self.nul = nul
        def direct(x):
            e = node[x]; t = e[0]
            if t == 'nt': return {e[1]}
            if t == 'seq': return direct(e[1]) | (direct(e[2]) if nul[e[1]] else set())
            if t == 'alt': return direct(e[1]) | direct(e[2])
            if t in ('star', 'not'): return direct(e[1])
            return set()
        self.calls = [direct(b) for b in self.body]

class Grounder:
    """Keys ('V',e,i,C), ('C',A,i,D), ('F',A,i,D); each has a set of possible values."""
    def __init__(self, g, n, word=None, alphabet=None, matches=None, limit=20_000_000):
        self.g, self.n, self.word, self.limit = g, n, word, limit
        self.matches = matches or (lambda e, tok: e[1] == tok)
        self.alphabet = alphabet
        self.ids, self.top, self.cls = {}, 0, []
        self.values, self.subs, self.queue = {}, {}, deque()
        self.cuts, self.grown, self.classes = {}, set(), {}
        if word is None:
            for i in range(n):
                self.exactly_one([self.var('In', i, t) for t in alphabet])
        self.root = ('V', g.start, 0, ())
        self.demand(self.root)
        while self.queue:
            fn, arg = self.queue.popleft()
            fn(arg)
        for key, vs in self.values.items():          # uniqueness of Val
            if key[0] == 'V' and len(vs) > 1:
                self.at_most_one([self.var(key, v) for v in vs])

    # ---- clauses
    def fresh(self):
        self.top += 1
        return self.top
    def var(self, *k):
        x = self.ids.get(k)
        if x is None:
            x = self.ids[k] = self.fresh()
        return x
    def add(self, c):
        self.cls.append(c)
        if len(self.cls) > self.limit:
            raise MemoryError(f'more than {self.limit:,} clauses')
    def at_most_one(self, xs):                       # sequential counter
        prev = None
        for x in xs[:-1]:
            s = self.fresh()
            self.add([-x, s])
            if prev: self.add([-prev, s]); self.add([-prev, -x])
            prev = s
        if prev: self.add([-prev, -xs[-1]])
    def exactly_one(self, xs):
        self.add(list(xs)); self.at_most_one(xs)

    # ---- possible atoms
    def demand(self, key):
        if key not in self.values:
            self.values[key] = {}
            self.queue.append((self.install, key))
    def emit(self, premises, key, v):
        """premises -> atom(key, v)"""
        vs = self.values.setdefault(key, {})
        self.add([-p for p in premises] + [self.var(key, v)])
        if v not in vs:
            vs[v] = True
            for fn in self.subs.get(key, ()):
                self.queue.append((fn, v))
    def sub(self, key, fn):
        """call fn(v, variable) once for every possible value of key"""
        if key[0] == 'V':
            self.demand(key)
        call = lambda v: fn(v, self.var(key, v))
        self.subs.setdefault(key, []).append(call)
        for v in self.values.setdefault(key, {}):
            self.queue.append((call, v))

    def cut(self, C, A):
        key = (C, A)
        if key not in self.cuts:
            bound, keep, seen, todo = dict(C), set(), {A}, [A]
            while todo:
                for X in self.g.calls[todo.pop()]:
                    if X in bound: keep.add(X)
                    elif X not in seen: seen.add(X); todo.append(X)
            self.cuts[key] = tuple(p for p in C if p[0] in keep)
        return self.cuts[key]

    def leaf(self, key, x, i):
        e = self.g.node[x]
        if self.word is not None:
            hit = i < self.n and self.matches(e, self.word[i])
            self.emit([], key, i + 1 if hit else F)
            return
        if i == self.n:
            self.emit([], key, F); return
        if (i, x) not in self.classes:               # M <-> some matching token is at i
            ts = [self.var('In', i, t) for t in self.alphabet if self.matches(e, t)]
            m = self.classes[i, x] = self.fresh()
            self.add([-m] + ts)
            for t in ts: self.add([-t, m])
        m = self.classes[i, x]
        self.emit([m], key, i + 1)
        self.emit([-m], key, F)

    def install(self, key):
        _, x, i, C = key
        g = self.g
        e = g.node[x]; t = e[0]
        if t == 'eps':
            self.emit([], key, i)
        elif t in ('chr', 'tok', 'lit'):
            self.leaf(key, x, i)
        elif t == 'nt':
            A, bound = e[1], dict(C)
            if A in bound:                                               # hit
                self.emit([], key, bound[A])
            else:                                                        # call
                D = self.cut(C, A)
                self.grow(A, i, D)
                self.sub(('F', A, i, D), lambda v, p: self.emit([p], key, v))
        elif t == 'seq':
            a, b = e[1], e[2]
            def first(j, p):
                if j == F:
                    self.emit([p], key, F)
                else:
                    nxt = ('V', b, i, C) if j == i else ('V', b, j, ())  # seq_same / seq_later
                    self.sub(nxt, lambda w, q: self.emit([p, q], key, w))
            self.sub(('V', a, i, C), first)
        elif t == 'alt':
            def first(j, p):
                if j == F:
                    self.sub(('V', e[2], i, C), lambda w, q: self.emit([p, q], key, w))
                else:
                    self.emit([p], key, j)
            self.sub(('V', e[1], i, C), first)
        elif t == 'star':
            def first(j, p):
                if j == F or j == i:
                    self.emit([p], key, i)
                else:
                    self.sub(('V', x, j, ()), lambda w, q: self.emit([p, q], key, w))
            self.sub(('V', e[1], i, C), first)
        else:
            self.sub(('V', e[1], i, C),
                     lambda j, p: self.emit([p], key, i if j == F else F))

    def grow(self, A, i, D):
        if (A, i, D) in self.grown:
            return
        self.grown.add((A, i, D))
        cur, fin = ('C', A, i, D), ('F', A, i, D)
        self.emit([], cur, F)                                            # start
        def seed(v, p):
            if v == i and not self.g.nul[self.g.body[A]]:
                return
            E = tuple(sorted(D + ((A, v),), key=lambda q: q[0]))
            def result(w, q):
                if w != F and (v == F or v < w):
                    self.emit([p, q], cur, w)                            # grow
                else:
                    self.emit([p, q], fin, v)                            # stop
            self.sub(('V', self.g.body[A], i, E), result)
        self.sub(cur, seed)

    def stats(self):
        ctx = {k[3] for k in self.values if k[0] == 'V'}
        pairs = sum(k[0] == 'V' for k in self.values)
        return f'{pairs:,} (e,i,C) pairs, {len(ctx):,} distinct contexts, {self.top:,} vars, {len(self.cls):,} clauses'

    def result_var(self, v):
        return self.var(self.root, v) if v in self.values[self.root] else None

# ---------------- commands ----------------

def check(args):
    rng = random.Random(args.seed)
    chars = 'abcdefghijklmnopqrstuvwxyz'[:args.chars]
    known = unknown = 0
    for t in range(args.grammars):
        k = rng.randint(1, args.nonterminals)
        rules = [random_expr(rng, k, chars, args.depth) for _ in range(k)]
        g = Grammar(rules)
        n = rng.randint(0, args.max_len)
        w = ''.join(rng.choice(chars) for _ in range(n))
        want = evaluate(rules, w, 0, {}, ('nt', 0))
        def fail(msg):
            sys.exit(f'MISMATCH {msg} w={w!r} rules={[show(r) for r in rules]}')
        G = Grounder(g, n, w)
        q = G.result_var(want)
        with Solver(name='cadical153', bootstrap_with=G.cls) as s:
            if q is None or not s.solve() or not s.solve([q]) or s.solve([-q]):
                fail(f'known, want {want}')
        known += 1
        if t % 3 == 0:
            G = Grounder(g, n, alphabet=list(chars))
            words = [''.join(u) for u in itertools.product(chars, repeat=n)]
            good = [u for u in words if evaluate(rules, u, 0, {}, ('nt', 0)) == n]
            q = G.result_var(n)
            with Solver(name='cadical153', bootstrap_with=G.cls) as s:
                found = []
                while q is not None and s.solve([q]):        # enumerate every accepted word
                    model = set(x for x in s.get_model() if x > 0)
                    u = ''.join(next(c for c in chars if G.var('In', i, c) in model) for i in range(n))
                    found.append(u)
                    s.add_clause([-G.var('In', i, c) for i, c in enumerate(u)] or [-q])
            if sorted(found) != good:
                fail(f'unknown n={n}: solver {sorted(found)} expected {good}')
            unknown += 1
    print(f'all agree: {known} known inputs; {unknown} unknown-input cases (every solution enumerated)')

def load_python(path):
    names, rules = python_peg.load(path)
    return names, rules, Grammar(rules, ('nt', names.index('file')))

def python_known(args):
    _, _, g = load_python(args.gram)
    samples = dict(python_peg.SAMPLES)
    for p in args.files:
        samples[p.rsplit('/', 1)[-1]] = open(p, encoding='utf-8').read()
    for label, src in samples.items():
        w = python_peg.tokens(src)
        t0 = time.time()
        G = Grounder(g, len(w), w, matches=python_peg.matches)
        t1 = time.time()
        q = G.result_var(len(w))
        with Solver(name='cadical153', bootstrap_with=G.cls) as s:
            ok = q is not None and s.solve([q]) and not s.solve([-q])
        print(f'{label:12} {len(w):5} tokens  accepted={ok}  ground {t1-t0:.1f}s solve {time.time()-t1:.1f}s\n'
              f'             {G.stats()}', flush=True)

def alphabet_of(rules):
    lits = set()
    def walk(e):
        if e[0] == 'lit': lits.add(e[1])
        elif e[0] in ('seq', 'alt', 'star', 'not'):
            for x in e[1:]: walk(x)
    for r in rules: walk(r)
    ts = [('NAME' if s[0].isalpha() or s[0] == '_' else 'OP', s) for s in sorted(lits)]
    return ts + [('NAME', 'x'), ('NUMBER', '1'), ('STRING', "'s'"), ('NEWLINE', '\n'),
                 ('INDENT', '    '), ('DEDENT', ''), ('ENDMARKER', '')]

def render(toks):
    lines, cur, depth = [], [], 0
    for kind, s in toks:
        if kind == 'INDENT': depth += 1
        elif kind == 'DEDENT': depth -= 1
        elif kind in ('NEWLINE', 'ENDMARKER'):
            if cur: lines.append('    ' * depth + ' '.join(cur)); cur = []
        else: cur.append(s)
    return '\n'.join(lines) + '\n'

def python_unknown(args):
    _, rules, g = load_python(args.gram)
    sigma = alphabet_of(rules)
    t0 = time.time()
    G = Grounder(g, args.n, alphabet=sigma, matches=python_peg.matches)
    print(f'n={args.n}: {G.stats()}; ground {time.time()-t0:.1f}s', flush=True)
    q = G.result_var(args.n)
    if q is None:
        print('no token string of this length can parse'); return
    for want in args.need:
        G.add([G.var('In', i, t) for i in range(args.n) for t in sigma if t[1] == want])
    with Solver(name='cadical153', bootstrap_with=G.cls) as s:
        for _ in range(args.count):
            t1 = time.time()
            if not s.solve([q]):
                print('UNSAT'); break
            model = set(x for x in s.get_model() if x > 0)
            w = [next(t for t in sigma if G.var('In', i, t) in model) for i in range(args.n)]
            src = render(w)
            try: compile(src, 'x', 'exec'); verdict = 'CPython accepts'
            except SyntaxError as err: verdict = f'CPython rejects: {err.msg}'
            direct = python_peg.parse(rules, *python_peg.analyse(rules)[:2], w, g.node[g.start], 'sharper')[0]
            print(f'--- solve {time.time()-t1:.1f}s; direct evaluator consumes {direct}/{args.n}; {verdict}\n{src}', flush=True)
            s.add_clause([-G.var('In', i, t) for i, t in enumerate(w)])

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('check')
    c.add_argument('-k', '--nonterminals', type=int, default=3)
    c.add_argument('-c', '--chars', type=int, default=2)
    c.add_argument('-n', '--max-len', type=int, default=4)
    c.add_argument('--depth', type=int, default=2)
    c.add_argument('--grammars', type=int, default=3000)
    c.add_argument('--seed', type=int, default=0)
    p = sub.add_parser('python'); p.add_argument('gram'); p.add_argument('files', nargs='*')
    u = sub.add_parser('solve'); u.add_argument('gram'); u.add_argument('-n', type=int, default=10)
    u.add_argument('--need', nargs='*', default=[]); u.add_argument('--count', type=int, default=3)
    args = ap.parse_args()
    {'check': check, 'python': python_known, 'solve': python_unknown}[args.cmd](args)

if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    main()
