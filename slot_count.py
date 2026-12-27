#!/usr/bin/env python3
"""How many context slots per position does the slot theory need?
Counts the distinct contexts that evaluation visits (empty one included).
  python3 slot_count.py -m 4 -n 6
"""
import argparse

def E(*alts):                      # alternatives, each a tuple of items
    return alts

def count(rules, w, restrict=True):
    n, k = len(w), len(rules)
    def left(A):                   # nonterminals callable without consuming (no nullables here)
        seen, todo = {A}, [A]
        while todo:
            for alt in rules[todo.pop()]:
                x = alt[0]
                if isinstance(x, int) and x not in seen:
                    seen.add(x); todo.append(x)
        return seen
    R = [left(A) for A in range(k)]
    used = [{frozenset()} for _ in range(n + 1)]
    memo = {}
    def body(A, i, C):
        if (A, i, C) not in memo:
            used[i].add(C)
            res = None
            for alt in rules[A]:
                q = i
                for x in alt:
                    if isinstance(x, int):
                        q = call(x, q, C if q == i else frozenset())
                    else:
                        q = q + 1 if q < n and w[q] == x else None
                    if q is None:
                        break
                if q is not None:
                    res = q
                    break
            memo[A, i, C] = res
        return memo[A, i, C]
    def call(A, i, C):
        d = dict(C)
        if A in d:
            return d[A]
        base = frozenset((X, v) for X, v in C if not restrict or X in R[A])
        cur = None
        while True:
            r = body(A, i, base | {(A, cur)})
            if r is not None and (cur is None or r > cur):
                cur = r
            else:
                return cur
    result = call(0, 0, frozenset())
    return max(len(s) for s in used), result

def ring(m):     # A_i <- A_{i+1} 'a' / 'b'
    return [E(((i + 1) % m, 'a'), ('b',)) for i in range(m)]

def dense(m):    # A_i <- A_0 'a' / ... / A_{m-1} 'a' / 'b'
    return [E(*[(j, 'a') for j in range(m)], ('b',)) for i in range(m)]

def tower(m):    # A_i <- A_i 'a' / A_{i+1};  last <- 'b'   (m separate direct recursions)
    return [E((i, 'a'), (i + 1,)) for i in range(m)] + [E(('b',))]

def bound(name, m, n):             # 1 + sum over components S of ((n+3)^|S| - 1)
    return 1 + (m + 1) * (n + 2) if name == 'tower' else (n + 3) ** m

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('-m', '--max-nonterminals', type=int, default=4)
    ap.add_argument('-n', '--length', type=int, default=6)
    a = ap.parse_args()
    w = 'b' + 'a' * (a.length - 1)
    print(f'input {w!r}\nfamily  m  slots(restricted)  slots(unrestricted)  context bound')
    for name, g in (('tower', tower), ('ring', ring), ('dense', dense)):
        for m in range(1, a.max_nonterminals + 1):
            r, x = count(g(m), w)
            u, y = count(g(m), w, restrict=False)
            assert x == y
            print(f'{name:6} {m:2} {r:18} {u:20} {bound(name, m, a.length):14,}')
