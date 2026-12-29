# PEG with bounded left recursion: binary end positions

Matches `BSat` and `Cells` in `BoundedLR_Bits.lean`. `L` = bits, `2^L > n`.

## Cells (static)
A cell `x = (e, i, C)`: expression, start position, context.
- `kid(x, a)` is the cell `(a, i, cut(C, a))`: same position, C restricted to
  the seeds `a` can run into.
- `at(a, j)` is the cell `(a, j, empty)`, for `j > i`.
- `body(x, v)` for a call to unbound `A`, with `D = cut(C, A)`:
  the cell `(body(A), i, cut(D[A:=v], body(A)))`.
- Seeds `v`: `fail` or `i..n` (`i` only if `A` can match empty).

## Unknowns
`match(x)`, `fail(x)`, `end(x, l)`, `dec(x, t, q)` (low t bits of end(x) spell q),
and per `(A, i, D)`: `cur(v)`, `fin(v)`.

`x := y` abbreviates the clauses
```
fail(y) -> fail(x)
match(y) -> match(x)
match(y), end(y,l) -> end(x,l)
match(y), not end(y,l) -> not end(x,l)
```
`x := v` (constant) is `fail(x)` if v = fail, else `match(x)` plus one unit per bit.

## Clauses
```
match(x), fail(x) -> False

dec(x,0,0)
dec(x,t,q), end(x,t)     -> dec(x,t+1,q+2^t)      -- t < L
dec(x,t,q), not end(x,t) -> dec(x,t+1,q)          -- t < L

eps(x) -> x := i
tok(x), tokOK(x)     -> x := i+1
tok(x), not tokOK(x) -> x := fail

-- alternative, not, star (a = left/only child, y = kid(x,a))
alt(x), match(y) -> x := y
alt(x), fail(y)  -> x := kid(x,b)
neg(x), match(y) -> fail(x)
neg(x), fail(y)  -> x := i
star(x), fail(y)               -> x := i
star(x), match(y), dec(y,L,i)  -> x := i
star(x), match(y), dec(y,L,j)  -> x := at(star node, j)    -- j > i

-- sequence, pivot read from the left child's bits (no rc, no pivot variables)
seq(x), fail(y)               -> fail(x)
seq(x), match(y), dec(y,L,i)  -> x := kid(x,b)
seq(x), match(y), dec(y,L,j)  -> x := at(b, j)             -- j > i

-- sequence whose left child is a call with seed v already in C (static pivot)
v = fail  :  fail(x)
v = i     :  x := kid(x,b)
v = j > i :  x := at(b, j)

-- call to A
C(A) = v              -> x := v
C(A) undefined        -> cur(fail)
cur(v), fail(body(x,v))                                 -> fin(v)
cur(v), match(body(x,v)), dec(body(x,v),L,j)  [j > v]   -> cur(j)
cur(v), match(body(x,v)), dec(body(x,v),L,j)  [j <= v]  -> fin(v)
fin(v) -> x := v
```
`fail > j` is false: every position is longer than `fail`.
The static-pivot clauses replace the general ones for those cells.

## Proved
Every satisfying assignment holds, in every cell, exactly the result of bounded
left recursion (`bits_exact`), and one always exists (`bmodel_sat`). No totality
or one-hot clauses are needed.

## Rewrites to apply first
```
A x / A y      = A (x / y)          (factor)
A <- A α / β   = β α*               (direct_lr_static: α, β cannot run into A)
```
