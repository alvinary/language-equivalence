#!/usr/bin/env python3
"""Left recursion and context counts for CPython's PEG grammar.
  pip install pegen
  curl -LO https://raw.githubusercontent.com/python/cpython/3.13/Grammar/python.gram
  python3 python_peg.py python.gram
invalid_* rules and alternatives that only raise errors are dropped; the cut is ignored."""
import io, keyword, sys, threading, tokenize
from pegen.build import build_parser
import pegen.grammar as pg

F = 'F'
EPS = ('eps',)

def load(path):
    g, _, _ = build_parser(path)
    names = [n for n in g.rules if not n.startswith('invalid_')]
    ix = {n: i for i, n in enumerate(names)}
    def seq(xs):
        if not xs: return EPS
        e = xs[-1]
        for x in reversed(xs[:-1]): e = ('seq', x, e)
        return e
    def rhs(r):
        alts = [seq([node(i.item) for i in a.items if not isinstance(i.item, pg.Cut)])
                for a in r.alts
                if not any('invalid_' in str(i.item) for i in a.items)
                and 'RAISE_' not in (a.action or '')]
        e = alts[-1]
        for x in reversed(alts[:-1]): e = ('alt', x, e)
        return e
    def node(x):
        if isinstance(x, pg.NameLeaf):
            return ('nt', ix[x.value]) if x.value in ix else ('tok', x.value)
        if isinstance(x, pg.StringLeaf): return ('lit', x.value[1:-1])
        if isinstance(x, pg.Group): return rhs(x.rhs)
        if isinstance(x, pg.Rhs): return rhs(x)
        if isinstance(x, pg.Opt): return ('alt', node(x.node), EPS)
        if isinstance(x, pg.Gather):
            e = node(x.node)
            return ('seq', e, ('star', ('seq', node(x.separator), e)))
        if isinstance(x, pg.Repeat0): return ('star', node(x.node))
        if isinstance(x, pg.Repeat1):
            e = node(x.node); return ('seq', e, ('star', e))
        if isinstance(x, pg.PositiveLookahead): return ('not', ('not', node(x.node)))
        if isinstance(x, pg.NegativeLookahead): return ('not', node(x.node))
        if isinstance(x, pg.Forced): return node(x.node)
        raise TypeError(type(x))
    return names, [rhs(g.rules[n].rhs) for n in names]

def analyse(rules):
    nul = {}
    def nullable(e):
        t = e[0]
        if t in ('eps', 'star', 'not'): return True
        if t in ('tok', 'lit'): return False
        if t == 'nt': return nul.get(e[1], False)
        a, b = nullable(e[1]), nullable(e[2])
        return (a and b) if t == 'seq' else (a or b)
    while True:
        new = {A: nullable(b) for A, b in enumerate(rules)}
        if new == nul: break
        nul = new
    def direct(e):
        t = e[0]
        if t == 'nt': return {e[1]}
        if t == 'seq': return direct(e[1]) | (direct(e[2]) if nullable(e[1]) else set())
        if t == 'alt': return direct(e[1]) | direct(e[2])
        if t in ('star', 'not'): return direct(e[1])
        return set()
    calls = [direct(b) for b in rules]
    reach = []
    for A in range(len(rules)):
        seen, todo = set(), [A]
        while todo:
            for X in calls[todo.pop()]:
                if X not in seen: seen.add(X); todo.append(X)
        reach.append(seen)
    comps = {frozenset({B for B in reach[A] if A in reach[B]}) for A in range(len(rules)) if A in reach[A]}
    return calls, reach, sorted(comps, key=len, reverse=True)

def tokens(src):
    skip = {tokenize.NL, tokenize.COMMENT, tokenize.ENCODING}
    return [(tokenize.tok_name[t.type], t.string)
            for t in tokenize.generate_tokens(io.StringIO(src).readline) if t.type not in skip]

def matches(e, tok):
    kind, s = tok
    if e[0] == 'lit':
        return s == e[1] and kind in ('NAME', 'OP')
    if e[1] == 'NAME': return kind == 'NAME' and not keyword.iskeyword(s)
    if e[1] == 'SOFT_KEYWORD': return kind == 'NAME' and keyword.issoftkeyword(s)
    return kind == e[1]

def parse(rules, calls, reach, w, start, mode):
    """Bounded left recursion. mode: which seeds a call keeps."""
    n, memo = len(w), {}
    used = [{()} for _ in range(n + 1)]
    def keep(A, bound):
        if mode == 'component': return reach[A]
        out, seen, todo = set(), {A}, [A]
        while todo:
            for X in calls[todo.pop()]:
                if X in bound: out.add(X)
                elif X not in seen: seen.add(X); todo.append(X)
        return out
    def ev(e, i, C):
        key = (id(e), i, C)
        if key in memo: return memo[key]
        t = e[0]
        if t == 'eps': r = i
        elif t in ('tok', 'lit'): r = i + 1 if i < n and matches(e, w[i]) else F
        elif t == 'nt':
            A, d = e[1], dict(C)
            if A in d: r = d[A]
            else:
                kept = keep(A, d)
                base = [(X, v) for X, v in C if X in kept]
                r = F
                while True:
                    # only left-recursive rules ever need their own seed
                    child = tuple(sorted(base + ([(A, r)] if A in reach[A] else []), key=lambda p: p[0]))
                    used[i].add(child)
                    x = ev(rules[A], i, child)
                    if A not in reach[A]: r = x; break
                    if not (x != F and (r == F or r < x)): break
                    r = x
        else:
            a = ev(e[1], i, C)
            if t == 'seq': r = F if a == F else ev(e[2], i, C) if a == i else ev(e[2], a, ())
            elif t == 'alt': r = ev(e[2], i, C) if a == F else a
            elif t == 'not': r = i if a == F else F
            else: r = i if a == F or a == i else ev(e, a, ())
        memo[key] = r
        return r
    result = ev(start, 0, ())
    return result, max(len(u) for u in used), sum(len(u) for u in used), len(memo)

SAMPLES = {
    'arithmetic': 'x = a + b * c - d / e ** 2\n',
    'attributes': 'r = a.b.c(d)[e].f(g.h, i[j:k]).l\n',
    'assignment': 'a.b[c].d = e.f = g\n',
    'function': 'def f(a, *b, c=1, **d):\n    if a < b <= c and not d:\n        return a | b ^ c & d << 2\n    for x.y in z:\n        x.y.z += 1\n',
    'match': 'match p:\n    case a.b.C(x=1) | [_, _]:\n        pass\n',
}

def main():
    names, rules = load(sys.argv[1] if len(sys.argv) > 1 else 'python.gram')
    calls, reach, comps = analyse(rules)
    print(f'{len(rules)} rules; left-recursive components:')
    for c in comps:
        heads = [names[h] for h in c if not has_cycle(calls, c - {h})]
        print(f'  size {len(c)}: {", ".join(sorted(names[x] for x in c))}'
              + (f'   [every cycle passes through: {", ".join(sorted(heads))}]' if len(c) > 1 else ''))
    start = ('nt', names.index('file'))
    print('\nsample       tokens  accepted   max/position (comp, sharp)  total (comp, sharp)')
    samples = dict(SAMPLES)
    for path in sys.argv[2:]:                  # extra real source files (without f-strings)
        samples[path.rsplit('/', 1)[-1]] = open(path, encoding='utf-8').read()
    for label, src in samples.items():
        compile(src, label, 'exec')            # CPython agrees that it is valid
        w = tokens(src)
        a = parse(rules, calls, reach, w, start, 'component')
        b = parse(rules, calls, reach, w, start, 'sharper')
        assert a[0] == b[0]
        print(f'{label:12} {len(w):6}  {str(a[0] == len(w)):8}  {a[1]:9} {b[1]:6} {a[2]:16} {b[2]:6}')

def has_cycle(calls, nodes):
    state = {}
    def go(x):
        state[x] = 1
        for y in calls[x] & nodes:
            if state.get(y) == 1 or (y not in state and go(y)): return True
        state[x] = 2
        return False
    return any(x not in state and go(x) for x in nodes)

if __name__ == '__main__':
    sys.setrecursionlimit(100000)
    threading.stack_size(512 * 1024 * 1024)
    t = threading.Thread(target=main); t.start(); t.join()
