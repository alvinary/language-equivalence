#!/usr/bin/env python3
"""Do the equality clauses (and lemmas) ever change an answer?  Random grammar pairs,
checked against exhaustive evaluation."""
import itertools, random, sys
from pysat.solvers import Solver
from ground_bits import Bits
from ground_sharp import Grammar
from eq_compare import add_equalities
from test_theory import evaluate, random_expr, show

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
differ = same = 0
for t in range(4000):
    k = rng.randint(1, 3)
    r1 = [random_expr(rng, k, 'ab', 2) for _ in range(k)]
    r2 = list(r1)
    if t % 3:                                              # change one rule
        r2[rng.randrange(k)] = random_expr(rng, k, 'ab', 2)
    n = rng.randint(0, 4)
    words = [''.join(u) for u in itertools.product('ab', repeat=n)]
    want = any((evaluate(r1, w, 0, {}, ('nt', 0)) == n) != (evaluate(r2, w, 0, {}, ('nt', 0)) == n) for w in words)
    b = Bits(n, alphabet=['a', 'b'])
    roots = [b.root(Grammar(r)) for r in (r1, r2)]
    b.run()
    a1, a2 = (b.accepts(x) for x in roots)
    b.add([a1, a2]); b.add([-a1, -a2])
    names = [f'N{i}' for i in range(k)]
    eqs = add_equalities(b, [names, names])
    with Solver(name='cadical153', bootstrap_with=b.cls) as s:
        for key, (_, e, rule) in sorted(eqs.items(), key=lambda p: -p[0][2]):
            if not rule and s.solve(assumptions=[-e]) is False:
                s.add_clause([e])
        got = s.solve()
    if got != want:
        sys.exit(f'MISMATCH n={n} want={want} {[show(r) for r in r1]} {[show(r) for r in r2]}')
    differ += want; same += not want
print(f'all agree: {differ} differing and {same} non-differing cases')
