#!/usr/bin/env python3
"""Differential test: ground the clauses in BoundedLR_theory.md, forward-chain
them, and compare the start symbol's result with a direct evaluator.

  python3 test_theory.py -k 2 -c 2 -n 3
  python3 test_theory.py -k 3 -c 3 -n 5 --grammars 200 --strings 10
"""
import argparse, itertools, random, re, sys, time

F = 'F'  # failure
ALPHABET = 'abcdefghijklmnopqrstuvwxyz'

def load_clauses(path):
    text = open(path, encoding='utf-8').read()
    block = text.split('## 5.')[1].split('```')[1]
    clauses = []
    for line in block.strip().split('\n'):
        # the uniqueness clause is checked after saturation, not used to derive
        if not line or line.startswith('Val(e,i,C,v) ∧ v≠w'):
            continue
        prem, head = line.split(' → ')
        # test h<n+2 last, once h has been bound by Cur
        clauses.append((sorted(prem.split(' ∧ '), key=lambda p: p == 'h<n+2'), head))
    return clauses

def atom(s):
    m = re.match(r'(¬?)(\w+)\((.*)\)$', s)
    return m[1], m[2], m[3].split(',')

class Mismatch(Exception):
    pass

def ground(clauses, rules, w):
    """Return the set of values v with Val(start,0,empty,v) derivable."""
    n, N = len(w), len(rules)
    seen = []
    st = {name: [] for name in 'Eps Chr Nt Seq Alt Star Not Rule'.split()}
    def add(e):
        if e in seen:
            return
        seen.append(e)
        t = e[0]
        if t == 'eps':
            st['Eps'].append((e,))
        elif t == 'chr':
            st['Chr'].append((e, e[1]))
        elif t == 'nt':
            st['Nt'].append((e, e[1]))
            add(rules[e[1]])
        else:
            name = {'seq': 'Seq', 'alt': 'Alt', 'star': 'Star', 'not': 'Not'}[t]
            st[name].append((e,) + e[1:])
            for x in e[1:]:
                add(x)
    start = ('nt', 0)
    add(start)
    for A, body in enumerate(rules):
        st['Rule'].append((A, body))
        add(body)

    contexts = {i: list(itertools.product([None, F] + list(range(i, n + 1)), repeat=N))
                for i in range(n + 1)}
    empty = (None,) * N
    better = lambda v, x: x != F and (v == F or v < x)
    val, cur, by_key = set(), set(), {}

    def unify(args, fact, env):
        env = dict(env)
        for a, f in zip(args, fact):
            if a == 'fail':
                if f != F:
                    return None
            elif a in env:
                if env[a] != f:
                    return None
            else:
                if a == 'j' and f == F:   # j ranges over positions only
                    return None
                env[a] = f
        return env

    def solve(prem, env):
        if not prem:
            yield env
            return
        p, rest = prem[0], prem[1:]
        if p == 'h<n+2':
            if env['h'] < n + 2:
                yield from solve(rest, env)
            return
        if p == 'i<j':
            if env['i'] < env['j']:
                yield from solve(rest, env)
            return
        neg, name, args = atom(p)
        if name == 'In':
            holds = env['i'] < n and w[env['i']] == env['c']
            if holds != bool(neg):
                yield from solve(rest, env)
        elif name == 'Better':
            if better(env['v'], env['w']) != bool(neg):
                yield from solve(rest, env)
        elif name == 'Free':
            if env['C'][env['A']] is None:
                yield from solve(rest, env)
        elif name == 'Bound':
            v = env['C'][env['A']]
            if v is not None:
                yield from solve(rest, {**env, 'v': v})
        elif name == 'Set':
            d = list(env['C'])
            d[env['A']] = env['v']
            yield from solve(rest, {**env, 'D': tuple(d)})
        elif name == 'Empty':
            yield from solve(rest, {**env, 'E': empty})
        else:
            if name == 'Val' and all(a in env for a in args[:3]):
                key = tuple(env[a] for a in args[:3])
                facts = [key + (x,) for x in by_key.get(key, ())]
            else:
                facts = list(val if name == 'Val' else cur if name == 'Cur' else st[name])
            for fact in facts:
                env2 = unify(args, fact, env)
                if env2 is not None:
                    yield from solve(rest, env2)

    changed = True
    while changed:
        changed = False
        for i in range(n, -1, -1):
            for prem, head in clauses:
                _, head_name, head_args = atom(head)
                for C in contexts[i]:
                    for env in list(solve(prem, {'i': i, 'C': C})):
                        def term(a):
                            if a == 'fail': return F
                            if a == '0': return 0
                            if a == 'i+1': return env['i'] + 1
                            if a == 'h+1': return env['h'] + 1
                            return env[a]
                        fact = tuple(term(a) for a in head_args)
                        target = val if head_name == 'Val' else cur
                        if fact not in target:
                            target.add(fact)
                            changed = True
                            if head_name == 'Val':
                                by_key.setdefault(fact[:3], set()).add(fact[3])
    for key, values in by_key.items():
        if len(values) > 1:
            raise Mismatch(f'uniqueness violated at {key}: {values}')
    return by_key.get((start, 0, empty), set())

def evaluate(rules, w, i, C, e):
    """Direct recursive evaluator of bounded left recursion."""
    n, t = len(w), e[0]
    if t == 'eps':
        return i
    if t == 'chr':
        return i + 1 if i < n and w[i] == e[1] else F
    if t == 'nt':
        A = e[1]
        if A in C:
            return C[A]
        cur = F
        while True:
            r = evaluate(rules, w, i, {**C, A: cur}, rules[A])
            if r != F and (cur == F or cur < r):
                cur = r
            else:
                return cur
    a = evaluate(rules, w, i, C, e[1])
    if t == 'seq':
        if a == F:
            return F
        return evaluate(rules, w, i, C, e[2]) if a == i else evaluate(rules, w, a, {}, e[2])
    if t == 'alt':
        return evaluate(rules, w, i, C, e[2]) if a == F else a
    if t == 'not':
        return i if a == F else F
    if a == F or a == i:  # star
        return i
    return evaluate(rules, w, a, {}, e)

def random_expr(rng, k, chars, max_depth, depth=0):
    if depth >= max_depth:
        ops = ['chr', 'nt', 'eps']
    else:
        ops = ['chr', 'nt', 'nt', 'eps', 'seq', 'seq', 'alt', 'alt', 'star', 'not']
    t = rng.choice(ops)
    if t == 'eps':
        return ('eps',)
    if t == 'chr':
        return ('chr', rng.choice(chars))
    if t == 'nt':
        return ('nt', rng.randrange(k))
    arity = 2 if t in ('seq', 'alt') else 1
    return (t,) + tuple(random_expr(rng, k, chars, max_depth, depth + 1) for _ in range(arity))

def show(e):
    t = e[0]
    if t == 'eps': return 'eps'
    if t == 'chr': return f"'{e[1]}'"
    if t == 'nt': return f'N{e[1]}'
    if t == 'seq': return f'({show(e[1])} {show(e[2])})'
    if t == 'alt': return f'({show(e[1])} / {show(e[2])})'
    if t == 'star': return show(e[1]) + '*'
    return '!' + show(e[1])

def inputs(rng, chars, max_len, limit):
    """All strings up to max_len, or a random sample of `limit` of them."""
    sizes = [len(chars) ** L for L in range(max_len + 1)]
    total = sum(sizes)
    if limit == 0 or limit >= total:
        for L in range(max_len + 1):
            for t in itertools.product(chars, repeat=L):
                yield ''.join(t)
        return
    for index in rng.sample(range(total), limit):  # uniform over all strings
        L = 0
        while index >= sizes[L]:
            index -= sizes[L]
            L += 1
        s = ''
        for _ in range(L):
            index, r = divmod(index, len(chars))
            s += chars[r]
        yield s

def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('-k', '--nonterminals', type=int, default=2, help='maximum per grammar')
    ap.add_argument('-c', '--chars', type=int, default=2, help='alphabet size (1-26)')
    ap.add_argument('-n', '--max-len', type=int, default=3, help='maximum string length')
    ap.add_argument('--grammars', type=int, default=500)
    ap.add_argument('--strings', type=int, default=4,
                    help='random strings per grammar; 0 means every string')
    ap.add_argument('--depth', type=int, default=2, help='maximum expression depth')
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--theory', default='BoundedLR_theory.md')
    args = ap.parse_args()
    if not 1 <= args.chars <= 26:
        ap.error('--chars must be between 1 and 26')
    if args.nonterminals < 1 or min(args.max_len, args.strings, args.depth) < 0:
        ap.error('need --nonterminals >= 1 and non-negative sizes')

    clauses = load_clauses(args.theory)
    rng = random.Random(args.seed)
    chars = ALPHABET[:args.chars]
    print(f'worst-case contexts per position: {(args.max_len + 3) ** args.nonterminals:,}')
    checks, began = 0, time.time()
    for g in range(args.grammars):
        k = rng.randint(1, args.nonterminals)
        rules = [random_expr(rng, k, chars, args.depth) for _ in range(k)]
        for w in inputs(rng, chars, args.max_len, args.strings):
            want = evaluate(rules, w, 0, {}, ('nt', 0))
            try:
                got = ground(clauses, rules, w)
                if got != {want}:
                    raise Mismatch(f'theory gives {got}, evaluator gives {want}')
            except Mismatch as m:
                print(f'MISMATCH (grammar {g}, input {w!r}): {m}')
                for A, body in enumerate(rules):
                    print(f'  N{A} <- {show(body)}')
                sys.exit(1)
            checks += 1
    print(f'agree on {checks} grammar/input pairs in {time.time() - began:.1f}s')

if __name__ == '__main__':
    main()
