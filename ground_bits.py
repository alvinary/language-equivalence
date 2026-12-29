#!/usr/bin/env python3
"""Ground the binary-end-position theory (BoundedLR_Bits.lean) and compare grammars.
Needs ground_sharp.py, python_peg.py, test_theory.py beside it.

  python3 ground_bits.py check
  python3 ground_bits.py compare A.gram B.gram --rule file sum factor -n 4 6 8
A.gram may be 'python.gram'; B.gram may be 'rewrite' (A with its direct left
recursion replaced, as justified by direct_lr_static).

Clause instances are only made for results some input could produce.  That pruning
is certified for the one-hot theory (sharp_iff_paper), not for this encoding."""
import argparse, itertools, random, re, sys, time, multiprocessing as mp
from collections import deque
from pysat.solvers import Solver
from ground_sharp import Grammar, alphabet_of
from test_theory import F, evaluate, random_expr, show
import python_peg

class Bits:
    def __init__(self, n, word=None, alphabet=None, matches=None):
        self.n, self.L, self.word, self.alphabet = n, max(1, n.bit_length()), word, alphabet
        self.matches = matches or (lambda e, t: e[1] == t)
        self.top, self.cls, self.ids, self.queue = 0, [], {}, deque()
        self.may, self.subs, self.done, self.cuts, self.classes = {}, {}, set(), {}, {}
        self.true = self.var('true'); self.add([self.true])
        self.grown_state, self.rounds_on = {}, {}
        if word is None:
            for i in range(n):
                xs = [self.var('In', i, t) for t in alphabet]
                self.add(xs)
                prev = None
                for x in xs:                                     # sequential at-most-one
                    s = self.fresh()
                    self.add([-x, s])
                    if prev: self.add([-prev, s]); self.add([-prev, -x])
                    prev = s
    def fresh(self):
        self.top += 1
        return self.top
    def var(self, *k):
        x = self.ids.get(k)
        if x is None: x = self.ids[k] = self.fresh()
        return x
    def add(self, c):
        self.cls.append(c)

    # ---- possible results and subscriptions
    def post(self, key, v):
        vs = self.may.setdefault(key, {})
        if v not in vs:
            vs[v] = True
            for fn in self.subs.get(key, ()):
                self.queue.append((fn, v))
    def sub(self, key, fn):
        self.subs.setdefault(key, []).append(fn)
        for v in self.may.setdefault(key, {}):
            self.queue.append((fn, v))
    def run(self):
        while self.queue:
            fn, arg = self.queue.popleft()
            fn(arg)

    # ---- static helpers
    def cut(self, g, x, C):
        """seeds of C that expression node x can run into"""
        key = (g, x, C)
        if key not in self.cuts:
            G, bound, keep, seen = self.gs[g], dict(C), set(), set()
            def direct(y):
                e = G.node[y]; t = e[0]
                if t == 'nt': return {e[1]}
                if t == 'seq': return direct(e[1]) | (direct(e[2]) if G.nul[e[1]] else set())
                if t == 'alt': return direct(e[1]) | direct(e[2])
                if t in ('star', 'not'): return direct(e[1])
                return set()
            todo = list(direct(x))
            while todo:
                X = todo.pop()
                if X in seen: continue
                seen.add(X)
                if X in bound: keep.add(X)
                else: todo.extend(G.calls[X])
            self.cuts[key] = tuple(p for p in C if p[0] in keep)
        return self.cuts[key]

    def static_seed(self, C, A):
        return dict(C).get(A)

    # ---- cells
    def cell(self, g, x, i, C):
        key = (g, x, i, C)
        if key not in self.done:
            self.done.add(key)
            self.add([-self.var('m', key), -self.var('f', key)])          # excl
            self.queue.append((self.install, key))
        return key
    def has(self, guard, x, v):
        """guard -> cell x = v"""
        no = [-p for p in guard]
        if v == F:
            self.add(no + [self.var('f', x)])
        else:
            self.add(no + [self.var('m', x)])
            for l in range(self.L):
                b = self.var('bit', x, l)
                self.add(no + [b if v >> l & 1 else -b])
        self.post(x, v)
    def copy(self, guard, y, x, fail=True):
        """guard -> x := y"""
        if (y, x, tuple(guard)) in self.done: return
        self.done.add((y, x, tuple(guard)))
        no = [-p for p in guard]
        my, mx = self.var('m', y), self.var('m', x)
        if fail:
            self.add(no + [-self.var('f', y), self.var('f', x)])
        self.add(no + [-my, mx])
        for l in range(self.L):
            a, b = self.var('bit', y, l), self.var('bit', x, l)
            self.add(no + [-my, -a, b])
            self.add(no + [-my, a, -b])
        self.sub(y, lambda v: (fail or v != F) and self.post(x, v))
    def at_end(self, y, j):
        """literal dec(y, L, j): the end bits of y spell j (forward clauses only)"""
        prev, q = self.true, 0
        for t in range(self.L):
            bit = j >> t & 1
            q |= bit << t
            key = ('dec', y, t + 1, q)
            d = self.ids.get(key)
            if d is None:
                d = self.var(*key)
                b = self.var('bit', y, t)
                self.add([-prev, -b if bit else b, d])
            prev = d
        return prev

    def install(self, key):
        g, x, i, C = key
        G = self.gs[g]
        e = G.node[x]; t = e[0]
        sub_cell = lambda a: self.cell(g, a, i, self.cut(g, a, C))
        later = lambda a, j: self.cell(g, a, j, ())
        m, f = (lambda y: self.var('m', y)), (lambda y: self.var('f', y))
        if t == 'eps':
            self.has([], key, i)
        elif t in ('chr', 'tok', 'lit'):
            if i == self.n:
                self.has([], key, F)
            elif self.word is not None:
                self.has([], key, i + 1 if self.matches(e, self.word[i]) else F)
            else:
                if (i, e) not in self.classes:
                    ts = [self.var('In', i, s) for s in self.alphabet if self.matches(e, s)]
                    c = self.classes[i, e] = self.fresh()
                    self.add([-c] + ts)
                    for s in ts: self.add([-s, c])
                c = self.classes[i, e]
                self.has([c], key, i + 1)
                self.has([-c], key, F)
        elif t == 'nt':
            A, bound = e[1], dict(C)
            if A in bound:
                self.has([], key, bound[A])
            else:
                D = self.cut(g, x, C)
                self.grow(g, A, i, D)
                self.sub(('fin', g, A, i, D), lambda v: self.has([self.var('fin', g, A, i, D, v)], key, v))
        elif t == 'seq':
            a, b = e[1], e[2]
            ea = G.node[a]
            v = self.static_seed(C, ea[1]) if ea[0] == 'nt' else None
            if v is not None:                                           # static pivot
                if v == F: self.has([], key, F)
                else: self.copy([], sub_cell(b) if v == i else later(b, v), key)
                return
            ya = sub_cell(a)
            def first(j):
                if j == F:
                    self.add([-f(ya), f(key)]); self.post(key, F)
                else:
                    nxt = sub_cell(b) if j == i else later(b, j)
                    self.copy([m(ya), self.at_end(ya, j)], nxt, key)
            self.sub(ya, first)
        elif t == 'alt':
            ya = sub_cell(e[1])
            def first(j):
                if j == F: self.copy([f(ya)], sub_cell(e[2]), key)
                else: self.copy([m(ya)], ya, key, fail=False)
            self.sub(ya, first)
        elif t == 'not':
            ya = sub_cell(e[1])
            def first(j):
                if j == F: self.has([f(ya)], key, i)
                else: self.has([m(ya)], key, F)
            self.sub(ya, first)
        else:                                                           # star
            ya = sub_cell(e[1])
            def first(j):
                if j == F: self.has([f(ya)], key, i)
                elif j == i: self.has([m(ya), self.at_end(ya, i)], key, i)
                else: self.copy([m(ya), self.at_end(ya, j)], later(x, j), key)
            self.sub(ya, first)

    def grow(self, g, A, i, D):
        if ('grow', g, A, i, D) in self.done: return
        self.done.add(('grow', g, A, i, D))
        G = self.gs[g]
        cur, fin = ('cur', g, A, i, D), ('fin', g, A, i, D)
        self.add([self.var(*cur, F)]); self.post(cur, F)
        def seed(v):
            E = tuple(sorted(D + ((A, v),), key=lambda p: p[0]))
            y = self.cell(g, G.body[A], i, self.cut(g, G.body[A], E))
            c = self.var(*cur, v)
            def result(w):
                if w == F:
                    self.add([-c, -self.var('f', y), self.var(*fin, v)]); self.post(fin, v)
                    return
                if w == i and not G.nul[G.body[A]]: return
                longer = v == F or v < w
                key = cur if longer else fin
                val = w if longer else v
                self.add([-c, -self.var('m', y), -self.at_end(y, w), self.var(*key, val)])
                self.post(key, val)
            self.sub(y, result)
        self.sub(cur, seed)

    # ---- roots
    def root(self, G):
        if not hasattr(self, 'gs'): self.gs = []
        self.gs.append(G)
        return self.cell(len(self.gs) - 1, G.start, 0, ())
    def accepts(self, key):
        """variable equivalent to: the root matches the whole input"""
        a, mx = self.fresh(), self.var('m', key)
        bits = [self.var('bit', key, l) * (1 if self.n >> l & 1 else -1) for l in range(self.L)]
        self.add([-a, mx])
        for b in bits: self.add([-a, b])
        self.add([a, -mx] + [-b for b in bits])
        return a

# ---------------- round-limited variant (tested, not proved in Lean) ----------------

class Rounds(Bits):
    """A context is the stack of growths in progress, ((A, round), ...); the seed of A
    in round r is whatever the body produced in round r-1 (round 0 = fail).  A growth
    that is still improving in round H is forbidden, so witnesses are genuine but
    UNSAT only covers inputs whose grounded cells fit within H rounds."""
    def __init__(self, *a, H=4, **k):
        super().__init__(*a, **k)
        self.H = H

    def static_seed(self, C, A):
        return F if dict(C).get(A) == 1 else None

    def cut(self, g, x, C):
        """keep what x can run into, and what recomputing those seeds needs"""
        key = (g, x, C)
        if key not in self.cuts:
            G, keep = self.gs[g], []
            def reach(y, bound):
                e = G.node[y]; t = e[0]
                if t == 'nt': first = {e[1]}
                elif t == 'seq':
                    return reach(e[1], bound) | (reach(e[2], bound) if G.nul[e[1]] else set())
                elif t == 'alt': return reach(e[1], bound) | reach(e[2], bound)
                elif t in ('star', 'not'): return reach(e[1], bound)
                else: return set()
                seen, todo, hit = set(), list(first), set()
                while todo:
                    X = todo.pop()
                    if X in seen: continue
                    seen.add(X)
                    if X in bound: hit.add(X)
                    else: todo.extend(G.calls[X])
                return hit
            need = reach(x, dict(C))
            for k in range(len(C) - 1, -1, -1):
                A, r = C[k]
                if A in need:
                    keep.append(C[k])
                    if r > 1: need |= reach(G.body[A], dict(C[:k]))
            self.cuts[key] = tuple(reversed(keep))
        return self.cuts[key]

    def recursive(self, g, A):
        seen, todo = set(), list(self.gs[g].calls[A])
        while todo:
            X = todo.pop()
            if X not in seen: seen.add(X); todo.extend(self.gs[g].calls[X])
        return A in seen

    def longer(self, a, b):
        """literal: end(b) > end(a), a comparator over the L bits"""
        gt = -self.true
        for l in range(self.L):
            x, y, z = self.var('bit', a, l), self.var('bit', b, l), self.fresh()
            # z <-> (y and not x) or ((y or not x) and gt)
            self.add([-z, y, -x]); self.add([-z, y, gt]); self.add([-z, -x, gt])
            self.add([z, -y, x]); self.add([z, -y, -gt]); self.add([z, x, -gt])
            gt = z
        return gt

    def install(self, key):
        g, x, i, C = key
        G = self.gs[g]
        e = G.node[x]
        if e[0] != 'nt':
            return super().install(key)
        A = e[1]
        stack = [b for b, _ in C]
        if A in stack:                                   # recursive reference
            k = stack.index(A)
            r = C[k][1]
            if r == 1:
                self.has([], key, F)
            else:
                body = G.body[A]
                y = self.cell(g, body, i, self.cut(g, body, C[:k] + ((A, r - 1),)))
                self.copy([], y, key)
            return
        body = G.body[A]
        D = self.cut(g, x, C)
        if not self.recursive(g, A):                     # not left recursive
            self.copy([], self.cell(g, body, i, self.cut(g, body, D)), key)
            return
        self.growth(g, A, i, D, key)

    def growth(self, g, A, i, D, key):
        G = self.gs[g]
        body = G.body[A]
        gk = ('rounds', g, A, i, D)
        if gk not in self.ids:
            self.ids[gk] = self.fresh()
            state = self.grown_state[gk] = {'x': [], 'fail': False, 'vals': set()}
            def result_fail():
                state['fail'] = True
                for y in state['x']: self.post(y, F)
            def result(v):
                state['vals'].add(v)
                for y in state['x']: self.post(y, v)
            state['callers'] = []
            def start_round(h, prev, alive_prev, floor):
                """prev: cell of round h-1; floor: least end it can have if still alive"""
                y = self.cell(g, body, i, self.cut(g, body, D + ((A, h),)))
                alive = self.var('alive', gk, h)
                if h == 1:
                    self.add([-alive, self.var('m', y)]); self.add([alive, -self.var('m', y)])
                    self.add([alive, self.var('gfail', gk)]); self.add([-alive, -self.var('gfail', gk)])
                else:
                    gt = self.longer(prev, y)
                    my = self.var('m', y)
                    self.add([-alive, alive_prev]); self.add([-alive, my]); self.add([-alive, gt])
                    self.add([alive, -alive_prev, -my, -gt])
                if h == self.H:
                    self.add([-alive])                   # overflow is forbidden
                seen = {'min': None}
                def on(w):
                    if w == F:
                        if h == 1: result_fail()
                        return
                    if floor is not None and w <= floor[0]: return
                    if w == i and not G.nul[body]: return
                    result(w)
                    if seen['min'] is None:
                        seen['min'] = [w]
                        if h < self.H:
                            start_round(h + 1, y, alive, seen['min'])
                        nxt = self.var('alive', gk, h + 1) if h < self.H else -self.true
                        state.setdefault('take', []).append((alive, nxt, y))
                        for caller in state['callers']: self.take(alive, nxt, y, caller)
                    elif w < seen['min'][0]:
                        seen['min'][0] = w               # later rounds may now be longer
                        self.relax(g, body, i, D, A, h)
                self.sub(y, on)
                self.rounds_on.setdefault(gk, {})[h] = (y, on)
            start_round(1, None, None, None)
        state = self.grown_state[gk]
        state['callers'].append(key)
        state['x'].append(key)
        self.add([self.var('alive', gk, 1), self.var('f', key)])
        if state['fail']: self.post(key, F)
        for v in state['vals']: self.post(key, v)
        for alive, nxt, y in state.get('take', ()):
            self.take(alive, nxt, y, key)

    def take(self, alive, nxt, y, key):
        """round h was the last improvement: the call equals it"""
        self.copy([alive, -nxt], y, key, fail=False)

    def relax(self, g, body, i, D, A, h):
        nxt = self.rounds_on.get(('rounds', g, A, i, D), {}).get(h + 1)
        if nxt:
            y, on = nxt
            for v in list(self.may.get(y, ())):
                self.queue.append((on, v))

# ---------------- the two rewrites ----------------

def rewrite_direct_lr(rules):
    """A <- A a1 / A a2 / b...  becomes  (b...) (a1 / a2)*  when a's and b's cannot run into A."""
    G = Grammar(rules)
    def reaches(e, A):
        def direct(e):
            t = e[0]
            if t == 'nt': return {e[1]}
            if t == 'seq': return direct(e[1]) | (direct(e[2]) if nullable(e[1]) else set())
            if t == 'alt': return direct(e[1]) | direct(e[2])
            if t in ('star', 'not'): return direct(e[1])
            return set()
        seen, todo = set(), list(direct(e))
        while todo:
            X = todo.pop()
            if X not in seen: seen.add(X); todo.extend(G.calls[X])
        return A in seen
    def nullable(e):
        t = e[0]
        if t in ('eps', 'star', 'not'): return True
        if t == 'nt': return G.nul[G.body[e[1]]]
        if t == 'seq': return nullable(e[1]) and nullable(e[2])
        if t == 'alt': return nullable(e[1]) or nullable(e[2])
        return False
    def alts(e):
        return alts(e[1]) + alts(e[2]) if e[0] == 'alt' else [e]
    def join(xs):
        e = xs[-1]
        for x in reversed(xs[:-1]): e = ('alt', x, e)
        return e
    out, changed = list(rules), []
    for A, body in enumerate(rules):
        xs = alts(body)
        k = 0
        while k < len(xs) and xs[k][0] == 'seq' and xs[k][1] == ('nt', A): k += 1
        if not k or k == len(xs): continue
        alpha, beta = join([x[2] for x in xs[:k]]), join(xs[k:])
        if reaches(alpha, A) or reaches(beta, A): continue
        out[A] = ('seq', beta, ('star', alpha)); changed.append(A)
    return out, changed

# ---------------- CPython 3.8's EBNF grammar, read as a PEG ----------------

def load_ebnf(path):
    text = re.sub(r'#.*', '', open(path, encoding='utf-8').read())
    toks = re.findall(r"'[^']*'|\w+|[^\w\s]", text)
    starts = [i for i in range(len(toks) - 1) if toks[i + 1] == ':' and toks[i][0] != "'"]
    names = [toks[i] for i in starts]
    ix = {s: i for i, s in enumerate(names)}
    def seq(xs):
        e = xs[-1] if xs else ('eps',)
        for x in reversed(xs[:-1]): e = ('seq', x, e)
        return e
    def parse(ts, p):
        alts = []
        while True:
            items = []
            while p < len(ts) and ts[p] not in ('|', ')', ']'):
                t = ts[p]
                if t in ('(', '['):
                    e, p = parse(ts, p + 1)
                    if t == '[': e = ('alt', e, ('eps',))
                elif t[0] == "'": e = ('lit', t[1:-1])
                else: e = ('nt', ix[t]) if t in ix else ('tok', t)
                p += 1
                if p < len(ts) and ts[p] == '*': e = ('star', e); p += 1
                elif p < len(ts) and ts[p] == '+': e = ('seq', e, ('star', e)); p += 1
                items.append(e)
            alts.append(seq(items))
            if p < len(ts) and ts[p] == '|':
                p += 1; continue
            e = alts[-1]
            for x in reversed(alts[:-1]): e = ('alt', x, e)
            return e, p
    rules = [parse(toks[i + 2:(starts + [len(toks)])[k + 1]], 0)[0] for k, i in enumerate(starts)]
    return names, rules

# ---------------- correctness check ----------------

def check(args):
    rng = random.Random(args.seed)
    chars = 'abc'[:args.chars]
    known = unknown = rewritten = 0
    for t in range(args.grammars):
        k = rng.randint(1, 3)
        rules = [random_expr(rng, k, chars, 2) for _ in range(k)]
        if t % 2:                                   # make sure rewritable recursion occurs
            rules[0] = ('alt', ('seq', ('nt', 0), random_expr(rng, k, chars, 1)), random_expr(rng, k, chars, 1))
        n = rng.randint(0, args.max_len)
        w = ''.join(rng.choice(chars) for _ in range(n))
        want = evaluate(rules, w, 0, {}, ('nt', 0))
        def fail(msg):
            sys.exit(f'MISMATCH {msg} w={w!r} rules={[show(r) for r in rules]}')
        make = (lambda *a, **k: Rounds(*a, H=n + 2, **k)) if args.rounds else Bits
        b = make(n, w); r = b.root(Grammar(rules)); b.run()
        lits = [b.var('f', r)] if want == F else \
               [b.var('m', r)] + [b.var('bit', r, l) * (1 if want >> l & 1 else -1) for l in range(b.L)]
        with Solver(name='cadical153', bootstrap_with=b.cls) as s:
            if not s.solve() or not s.solve(lits) or any(s.solve([-x]) for x in lits):
                fail(f'known, want {want}')
        known += 1
        new, changed = rewrite_direct_lr(rules)
        if changed:
            if evaluate(new, w, 0, {}, ('nt', 0)) != want: fail('rewrite')
            rewritten += 1
        if t % 3 == 0:
            b = make(n, alphabet=list(chars)); r = b.root(Grammar(rules)); b.run()
            a = b.accepts(r)
            good = [''.join(u) for u in itertools.product(chars, repeat=n)
                    if evaluate(rules, ''.join(u), 0, {}, ('nt', 0)) == n]
            found = []
            with Solver(name='cadical153', bootstrap_with=b.cls) as s:
                while s.solve([a]):
                    model = set(x for x in s.get_model() if x > 0)
                    u = ''.join(next(c for c in chars if b.var('In', i, c) in model) for i in range(n))
                    found.append(u)
                    s.add_clause([-b.var('In', i, c) for i, c in enumerate(u)] or [-a])
                    if len(found) > len(chars) ** n: break
            if sorted(found) != good: fail(f'unknown: {sorted(found)} != {good}')
            unknown += 1
    print(f'all agree: {known} known, {unknown} unknown-input (all solutions), {rewritten} rewrites')

# ---------------- comparison ----------------

def load(spec, base):
    if spec == 'same':
        return base
    if spec.endswith('.ebnf'):
        return load_ebnf(spec)
    if spec == 'rewrite':
        names, rules = base
        return names, rewrite_direct_lr(rules)[0]
    return python_peg.load(spec)

def worker(pair, rule, n, H, ground_only, queue):
    sys.setrecursionlimit(100000)
    base = load(pair[0], None)
    other = load(pair[1], base)
    sigma = sorted(set(alphabet_of(base[1])) | set(alphabet_of(other[1])))
    t0 = time.time()
    if H:
        b = Rounds(n, alphabet=sigma, matches=python_peg.matches, H=H)
    else:
        b = Bits(n, alphabet=sigma, matches=python_peg.matches)
    roots = [b.root(Grammar(rules, ('nt', names.index(rule)))) for names, rules in (base, other)]
    b.run()
    a1, a2 = (b.accepts(r) for r in roots)
    b.add([a1, a2]); b.add([-a1, -a2])                      # exactly one grammar accepts
    queue.put(('ground', b.top, len(b.cls), time.time() - t0))
    if ground_only:
        queue.put(('solve', 0.0, 'not solved'))
        return
    with Solver(name='cadical153', bootstrap_with=b.cls) as s:
        t1 = time.time()
        if not s.solve():
            queue.put(('solve', time.time() - t1, 'no difference'))
        else:
            model = set(x for x in s.get_model() if x > 0)
            w = [next(t for t in sigma if b.var('In', i, t) in model) for i in range(n)]
            who = 'first only' if a1 in model else 'second only'
            took = time.time() - t1
            direct = [python_peg.parse(rules, *python_peg.analyse(rules)[:2], w,
                                       ('nt', names.index(rule)), 'sharper')[0] == n
                      for names, rules in (base, other)]          # independent confirmation
            ok = 'confirmed' if direct == [a1 in model, a2 in model] else 'NOT CONFIRMED'
            text = ' '.join(s if s.strip() else kind for kind, s in w)
            queue.put(('solve', took, f'{who} ({ok}): {text}'))

def compare(args):
    pair = (args.first, args.second)
    for rule in args.rule:
        for n in args.n:
            q = mp.Queue()
            p = mp.Process(target=worker, args=(pair, rule, n, args.rounds, args.ground_only, q))
            p.start()
            got = []
            deadline = time.time() + args.timeout
            while len(got) < 2 and time.time() < deadline and (p.is_alive() or not q.empty()):
                try: got.append(q.get(timeout=1))
                except Exception: pass
            p.kill(); p.join()
            line = f'{rule:10} n={n:2}'
            if got:
                _, nv, nc, tg = got[0]
                line += f' {nv:>9,} vars {nc:>10,} clauses ground {tg:5.1f}s'
            if len(got) == 2:
                line += f' solve {got[1][1]:6.1f}s  {got[1][2]}'
            else:
                line += f' no answer in {args.timeout}s'
            print(line, flush=True)
            if len(got) < 2: break

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('check')
    c.add_argument('--grammars', type=int, default=3000); c.add_argument('--seed', type=int, default=0)
    c.add_argument('-c', '--chars', type=int, default=2); c.add_argument('-n', '--max-len', type=int, default=4)
    c.add_argument('--rounds', action='store_true', help='check the round encoding with H = n+2')
    m = sub.add_parser('compare')
    m.add_argument('first'); m.add_argument('second')
    m.add_argument('--rule', nargs='+', default=['file'])
    m.add_argument('-n', type=int, nargs='+', default=[4, 6, 8])
    m.add_argument('--timeout', type=int, default=200)
    m.add_argument('--rounds', type=int, default=0, help='round limit H (0 = seed values)')
    m.add_argument('--ground-only', action='store_true')
    args = ap.parse_args()
    {'check': check, 'compare': compare}[args.cmd](args)

if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    main()
