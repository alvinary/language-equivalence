# Bounded left recursion for PEGs: ground first-order theory

Recognition semantics of Medeiros, Mascarenhas and Ierusalimschy, matching the
`Sat` clauses of `BoundedLR.lean` (certified there against a transcription of the
paper's rules). Parse strings and precedence levels are not covered.

## 1. Given

- A grammar: nonterminals `N`, a body `body(A)` for each, a start symbol `S`.
- Expressions: `eps`, character `c`, nonterminal `A`, `a b`, `a / b`, `a*`, `!a`.
- An input of length `n`.

## 2. Domains

| Variable | Ranges over |
|---|---|
| `e, a, b` | the set X: all bodies, their subexpressions, and `s` = the expression `S` |
| `A` | `N` |
| `c, d` | the alphabet |
| `i` | positions `0..n` |
| `j` | positions `i..n` (never `fail`) |
| `v, w` | `{fail} ∪ i..n` |
| `h` | levels `0..n+2` |
| `C, D` | contexts at `i`: partial maps from `N` to `{fail} ∪ i..n` |
| `E` | contexts at `j` |

In `Val(b,j,E,w)` and `Val(e,j,E,w)`, `w` ranges over `{fail} ∪ j..n`.

## 3. Static facts (computed before solving)

| Fact | True exactly when |
|---|---|
| `Eps(e)` | e is `eps` |
| `Chr(e,c)` | e is the character c |
| `Nt(e,A)` | e is the nonterminal A |
| `Seq(e,a,b)` | e is `a b` |
| `Alt(e,a,b)` | e is `a / b` |
| `Star(e,a)` | e is `a*` |
| `Not(e,a)` | e is `!a` |
| `Rule(A,b)` | b is `body(A)` |
| `Start(s)` | s is the expression `S` |
| `In(i,c)` | `i < n` and the input character at i is c |
| `Free(C,A)` | C is undefined at A |
| `Bound(C,A,v)` | C maps A to v |
| `Set(C,A,v,D)` | D equals C, except that D maps A to v |
| `Empty(E)` | E is undefined everywhere |
| `Better(v,w)` | w is a position, and v is `fail` or a smaller position |

## 4. Derived atoms (the unknowns)

- `Val(e,i,C,v)`: e, started at i in context C, gives v.
- `Cur(A,i,C,h,v)`: after h growth steps the seed of A at i is v.

## 5. Clauses

All variables are universally quantified. Each line is one implication whose
premise is a conjunction of literals.

```
Eps(e) → Val(e,i,C,i)
Chr(e,c) ∧ In(i,c) → Val(e,i,C,i+1)
Chr(e,c) ∧ ¬In(i,c) → Val(e,i,C,fail)

Nt(e,A) ∧ Bound(C,A,v) → Val(e,i,C,v)
Nt(e,A) ∧ Free(C,A) → Cur(A,i,C,0,fail)
Nt(e,A) ∧ Free(C,A) ∧ h<n+2 ∧ Cur(A,i,C,h,v) ∧ Rule(A,b) ∧ Set(C,A,v,D) ∧ Val(b,i,D,w) ∧ Better(v,w) → Cur(A,i,C,h+1,w)
Nt(e,A) ∧ Free(C,A) ∧ Cur(A,i,C,h,v) ∧ Rule(A,b) ∧ Set(C,A,v,D) ∧ Val(b,i,D,w) ∧ ¬Better(v,w) → Val(e,i,C,v)

Seq(e,a,b) ∧ Val(a,i,C,fail) → Val(e,i,C,fail)
Seq(e,a,b) ∧ Val(a,i,C,i) ∧ Val(b,i,C,w) → Val(e,i,C,w)
Seq(e,a,b) ∧ Val(a,i,C,j) ∧ i<j ∧ Empty(E) ∧ Val(b,j,E,w) → Val(e,i,C,w)

Alt(e,a,b) ∧ Val(a,i,C,j) → Val(e,i,C,j)
Alt(e,a,b) ∧ Val(a,i,C,fail) ∧ Val(b,i,C,w) → Val(e,i,C,w)

Star(e,a) ∧ Val(a,i,C,fail) → Val(e,i,C,i)
Star(e,a) ∧ Val(a,i,C,i) → Val(e,i,C,i)
Star(e,a) ∧ Val(a,i,C,j) ∧ i<j ∧ Empty(E) ∧ Val(e,j,E,w) → Val(e,i,C,w)

Not(e,a) ∧ Val(a,i,C,fail) → Val(e,i,C,i)
Not(e,a) ∧ Val(a,i,C,j) → Val(e,i,C,fail)

Val(e,i,C,v) ∧ v≠w → ¬Val(e,i,C,w)
```

## 6. Queries

The start symbol matches the whole input (add as a constraint):

```
Start(s) ∧ Empty(E) → Val(s,0,E,n)
```

To find where it stops instead, leave this out and read the `v` with
`Val(s,0,E,v)` true.

## 7. Optional: unknown input of fixed length n

Make `In(i,c)` an unknown for `i < n`, keep it false at `i = n`, and add:

```
In(i,c) ∧ c≠d → ¬In(i,d)
i<n ∧ ¬In(i,c1) ∧ ... ∧ ¬In(i,c(m-1)) → In(i,cm)
```

where `c1..cm` is the alphabet.

## 8. Reading a model

- `Val` is exact: it is true of the semantic result and nothing else.
- `Cur` may contain unsupported true atoms. Do not read parse information from it.
- Without the query of section 6, every grammar and input is satisfiable.
- The number of contexts grows like `(n+2)^|N|`. Grounding only contexts
  reachable from the empty one is a sensible optimization.