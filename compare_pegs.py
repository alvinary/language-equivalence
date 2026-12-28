#!/usr/bin/env python3
"""Is there a string of n tokens that python.gram accepts and a variant rejects?
  python3 compare_python.py python.gram variant.gram -n 6 8 10
Keep it beside ground_sharp.py, python_peg.py and test_theory.py."""
import argparse, time
from pysat.solvers import Solver
from ground_sharp import Grounder, load_python, alphabet_of, render
import python_peg

def compare(path1, path2, n):
    r1, r2 = load_python(path1), load_python(path2)
    sigma = sorted(set(alphabet_of(r1[1])) | set(alphabet_of(r2[1])))
    t0 = time.time()
    a, b = (Grounder(r[2], n, alphabet=sigma, matches=python_peg.matches) for r in (r1, r2))
    rename = {x: a.var(*k) for k, x in b.ids.items() if k[0] == 'In'}   # same input
    offset = a.top
    lit = lambda l: (1 if l > 0 else -1) * rename.get(abs(l), abs(l) + offset)
    q1, q2 = a.result_var(n), b.result_var(n)
    ground = time.time() - t0
    size = len(a.cls) + len(b.cls)
    if q1 is None:
        return f'n={n:2}: first grammar accepts nothing of this length'
    with Solver(name='cadical153', bootstrap_with=a.cls) as s:
        for c in b.cls:
            s.add_clause([lit(l) for l in c])
        query = [q1] + ([-lit(q2)] if q2 is not None else [])
        t1 = time.time()
        found = s.solve(query)
        head = f'n={n:2}: {size:>10,} clauses, ground {ground:5.1f}s, solve {time.time()-t1:6.1f}s: '
        if not found:
            return head + 'no difference'
        model = set(x for x in s.get_model() if x > 0)
        w = [next(t for t in sigma if a.var('In', i, t) in model) for i in range(n)]
        return head + 'differ on ' + repr(render(w))

if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('original'); ap.add_argument('variant')
    ap.add_argument('-n', type=int, nargs='+', default=[4, 6, 8])
    args = ap.parse_args()
    for n in args.n:
        print(compare(args.original, args.variant, n), flush=True)
