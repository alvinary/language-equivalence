# Bounded left recursion for PEGs: the pruned first-order theory

Matches `BoundedLR_Sharp.lean` (`Fwd`, `Uniq`, `Wanted`): sharper context
projection, grounding limited to reachable atoms, no growth level `h`.
Recognition only. A cut can be rewritten away first:
`a ~ b / rest` becomes `a b / !a rest`.

## 1. Given

A grammar (nonterminals `N`, `body(A)`, start symbol `S`), expressions
`eps`, `c`, `A`, `a b`, `a / b`, `a*`, `!a`, and an input of length `n`.

## 2. Domains

| Variable | Ranges over |
|---|---|
| `e, a, b` | bodies, their subexpressions, and `s` = the expression `S` |
| `A, X, Y` | `N` |
| `i` | positions `0..n` |
| `j` | positions `i..n` (never `fail`) |
| `v, w` | `{fail} ∪ i..n`. When it is a seed of `A`, `i` is allowed only if `A` can match empty |
| `C, D, E'` | contexts at `i`: partial maps from `N` to seeds |
| `E` | in `Set`: a context at `i`. With `Empty(E)`: the empty context |

In `Val(b,j,E,w)` and `Val(e,j,E,w)`, `w` ranges over `{fail} ∪ j..n`.

## 3. Static facts (computed before solving)

`Eps(e)`, `Chr(e,c)`, `Nt(e,A)`, `Seq(e,a,b)`, `Alt(e,a,b)`, `Star(e,a)`,
`Not(e,a)` describe each expression. `Rule(A,b)`: b is `body(A)`.
`Start(s)`. `In(i,c)`: `i < n` and the input has c at i.

`Free(C,A)`, `Bound(C,A,v)`, `Empty(E)`; `Set(D,A,v,E)`: E is D with A set to v.
`Better(v,w)`: w is a position, and v is `fail` or smaller.

`Nul(e)` (may match empty) is the least set closed under:

```
Eps(e) → Nul(e)
Star(e,a) → Nul(e)
Not(e,a) → Nul(e)
Nt(e,A) ∧ Rule(A,b) ∧ Nul(b) → Nul(e)
Seq(e,a,b) ∧ Nul(a) ∧ Nul(b) → Nul(e)
Alt(e,a,b) ∧ Nul(a) → Nul(e)
Alt(e,a,b) ∧ Nul(b) → Nul(e)
```

`Calls(e,X)` (e may call X before consuming input) is the least set closed under:

```
Nt(e,X) → Calls(e,X)
Seq(e,a,b) ∧ Calls(a,X) → Calls(e,X)
Seq(e,a,b) ∧ Nul(a) ∧ Calls(b,X) → Calls(e,X)
Alt(e,a,b) ∧ Calls(a,X) → Calls(e,X)
Alt(e,a,b) ∧ Calls(b,X) → Calls(e,X)
Star(e,a) ∧ Calls(a,X) → Calls(e,X)
Not(e,a) ∧ Calls(a,X) → Calls(e,X)
```

`Reach(C,e,X)` (e can run into X from C) is the least set closed under:

```
Calls(e,X) → Reach(C,e,X)
Reach(C,e,Y) ∧ Free(C,Y) ∧ Rule(Y,b) ∧ Calls(b,X) → Reach(C,e,X)
```

`Cut(C,A,D)`: with `a` the expression `A`, D equals C on every X with
`Reach(C,a,X)` and is undefined elsewhere.

## 4. What to ground: `Want(e,i,C)`

Computed before solving, together with `May`, an over-approximation of `Val`.
`May`, `MayCur` and `MayFin` are the least sets closed under the clauses of
section 5 read with `Val`, `Cur`, `Fin` renamed, where for `i < n` **both** `Chr`
clauses fire whatever the input is, and at `i = n` only the `¬In` clause fires
(for a known input you may use `In` as written).
`Want` is the least set closed under:

```
Start(s) ∧ Empty(E) → Want(s,0,E)

Want(e,i,C) ∧ Seq(e,a,b) → Want(a,i,C)
Want(e,i,C) ∧ Seq(e,a,b) ∧ May(a,i,C,i) → Want(b,i,C)
Want(e,i,C) ∧ Seq(e,a,b) ∧ May(a,i,C,j) ∧ i<j ∧ Empty(E) → Want(b,j,E)
Want(e,i,C) ∧ Alt(e,a,b) → Want(a,i,C)
Want(e,i,C) ∧ Alt(e,a,b) ∧ May(a,i,C,fail) → Want(b,i,C)
Want(e,i,C) ∧ Star(e,a) → Want(a,i,C)
Want(e,i,C) ∧ Star(e,a) ∧ May(a,i,C,j) ∧ i<j ∧ Empty(E) → Want(e,j,E)
Want(e,i,C) ∧ Not(e,a) → Want(a,i,C)

Want(e,i,C) ∧ Nt(e,A) ∧ Free(C,A) ∧ Cut(C,A,D) ∧ Rule(A,b) ∧ Set(D,A,fail,E) → Want(b,i,E)
Want(e,i,C) ∧ Nt(e,A) ∧ Free(C,A) ∧ Cut(C,A,D) ∧ Rule(A,b) ∧ Set(D,A,v,E) ∧ Want(b,i,E) ∧ May(b,i,E,w) ∧ Better(v,w) ∧ Set(D,A,w,E') → Want(b,i,E')
```

Using any larger closed set (even every triple) is also correct.

## 5. Clauses given to the solver

The unknowns are `Val(e,i,C,v)`, `Cur(A,i,D,v)` (a seed reached while growing A)
and `Fin(A,i,D,v)` (the result of that growth).

```
Want(e,i,C) ∧ Eps(e) → Val(e,i,C,i)
Want(e,i,C) ∧ Chr(e,c) ∧ In(i,c) → Val(e,i,C,i+1)
Want(e,i,C) ∧ Chr(e,c) ∧ ¬In(i,c) → Val(e,i,C,fail)

Want(e,i,C) ∧ Nt(e,A) ∧ Bound(C,A,v) → Val(e,i,C,v)
Want(e,i,C) ∧ Nt(e,A) ∧ Free(C,A) ∧ Cut(C,A,D) → Cur(A,i,D,fail)
Want(e,i,C) ∧ Nt(e,A) ∧ Free(C,A) ∧ Cut(C,A,D) ∧ Cur(A,i,D,v) ∧ Rule(A,b) ∧ Set(D,A,v,E) ∧ Val(b,i,E,w) ∧ Better(v,w) → Cur(A,i,D,w)
Want(e,i,C) ∧ Nt(e,A) ∧ Free(C,A) ∧ Cut(C,A,D) ∧ Cur(A,i,D,v) ∧ Rule(A,b) ∧ Set(D,A,v,E) ∧ Val(b,i,E,w) ∧ ¬Better(v,w) → Fin(A,i,D,v)
Want(e,i,C) ∧ Nt(e,A) ∧ Free(C,A) ∧ Cut(C,A,D) ∧ Fin(A,i,D,v) → Val(e,i,C,v)

Want(e,i,C) ∧ Seq(e,a,b) ∧ Val(a,i,C,fail) → Val(e,i,C,fail)
Want(e,i,C) ∧ Seq(e,a,b) ∧ Val(a,i,C,i) ∧ Val(b,i,C,w) → Val(e,i,C,w)
Want(e,i,C) ∧ Seq(e,a,b) ∧ Val(a,i,C,j) ∧ i<j ∧ Empty(E) ∧ Val(b,j,E,w) → Val(e,i,C,w)

Want(e,i,C) ∧ Alt(e,a,b) ∧ Val(a,i,C,j) → Val(e,i,C,j)
Want(e,i,C) ∧ Alt(e,a,b) ∧ Val(a,i,C,fail) ∧ Val(b,i,C,w) → Val(e,i,C,w)

Want(e,i,C) ∧ Star(e,a) ∧ Val(a,i,C,fail) → Val(e,i,C,i)
Want(e,i,C) ∧ Star(e,a) ∧ Val(a,i,C,i) → Val(e,i,C,i)
Want(e,i,C) ∧ Star(e,a) ∧ Val(a,i,C,j) ∧ i<j ∧ Empty(E) ∧ Val(e,j,E,w) → Val(e,i,C,w)

Want(e,i,C) ∧ Not(e,a) ∧ Val(a,i,C,fail) → Val(e,i,C,i)
Want(e,i,C) ∧ Not(e,a) ∧ Val(a,i,C,j) → Val(e,i,C,fail)

Want(e,i,C) ∧ Val(e,i,C,v) ∧ v≠w → ¬Val(e,i,C,w)
```

## 6. Query

To require that the start symbol match the whole input:

```
Start(s) ∧ Empty(E) → Val(s,0,E,n)
```

Without it, every grammar and input is satisfiable, and `Val(s,0,E,v)` is true
for exactly the semantic result `v`. `Cur` and `Fin` may contain unsupported
true atoms, so do not read parse information from them.

## 7. Unknown input of fixed length n

Make `In(i,c)` unknown for `i < n` and false at `i = n`:

```
In(i,c) ∧ c≠d → ¬In(i,d)
i<n ∧ ¬In(i,c1) ∧ ... ∧ ¬In(i,c(m-1)) → In(i,cm)
```
