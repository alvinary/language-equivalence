# Bounded CFG problems: ground first-order theory

After Axelsson, Heljanko and Lange (ICALP 2008). Matches `CFG.lean`.

## Given
A grammar in binary normal form (`A → ε | c | B | B C`) that is **acyclic**
(below), and a word of length `n ≥ 1`, known or unknown.

## Static facts (computed before solving)
- `Term(A,c)`: `A → c` is a rule. `Bin(A,B,C)`: `A → B C` is a rule.
- `Nul(A)`: A derives the empty word.
- `Step(A,B)`: `A ≠ B`, and `A → B`, or `A → B C` or `A → C B` with `Nul(C)`.
- Acyclic means `Step` has no cycle.
- `AltTerm(A,i,j,m,c)`, `AltStep(A,i,j,m,B)`, `AltBin(A,i,j,m,B,C,x)`: the m-th
  justification of A over `i..j`, numbering from 1 without gaps all of:
  each `c` with `Term(A,c)` if `j = i+1`; each `B` with `Step(A,B)`; each
  `(B,C,x)` with `Bin(A,B,C)` and `i < x < j`.
- `Last(A,i,j,m)`: m is the number of justifications (0 if none). `Succ(p,m)`: m = p+1.

## Unknowns
`D(A,i,j)`: A derives positions `i..j`. `P(A,i,j,m)`: a justification is chosen
among the first m. `In(i,c)`: character i is c (static for a known word).

All variables are universally quantified; `0 ≤ i < j ≤ n`.

## Forward clauses: everything derivable is true
```
Term(A,c) ∧ In(i,c) → D(A,i,i+1)
Step(A,B) ∧ D(B,i,j) → D(A,i,j)
Bin(A,B,C) ∧ D(B,i,x) ∧ D(C,x,j) ∧ i<x ∧ x<j → D(A,i,j)
```

## Support clauses: everything true is derivable
```
P(A,i,j,0) → ⊥
Last(A,i,j,m) ∧ D(A,i,j) → P(A,i,j,m)
AltTerm(A,i,j,m,c) ∧ Succ(p,m) ∧ P(A,i,j,m) ∧ ¬P(A,i,j,p) → In(i,c)
AltStep(A,i,j,m,B) ∧ Succ(p,m) ∧ P(A,i,j,m) ∧ ¬P(A,i,j,p) → D(B,i,j)
AltBin(A,i,j,m,B,C,x) ∧ Succ(p,m) ∧ P(A,i,j,m) ∧ ¬P(A,i,j,p) → D(B,i,x)
AltBin(A,i,j,m,B,C,x) ∧ Succ(p,m) ∧ P(A,i,j,m) ∧ ¬P(A,i,j,p) → D(C,x,j)
```
(`X → ⊥` is the unit clause `¬X`.)

## Unknown word
```
In(i,c) ∧ c≠d → ¬In(i,d)
¬In(i,c1) ∧ ... ∧ ¬In(i,c(k-1)) → In(i,ck)      for i < n, alphabet c1..ck
```

## Problems at length n (start symbols S, T of grammars G, H)
You only need the half that matches the sign of the query.

| Question | Clauses | Query |
|---|---|---|
| word in L(G) | support G | `D(S,0,n)` |
| word not in L(G) | forward G | `¬D(S,0,n)` |
| some word in both | support G, support H | `D(S,0,n)`, `D(T,0,n)` |
| some word in L(G) not L(H) | support G, forward H | `D(S,0,n)`, `¬D(T,0,n)` |
| some word not in L(G) | forward G | `¬D(S,0,n)` |
| L(G), L(H) differ | both halves of both | `D(S,0,n)` differs from `D(T,0,n)` |

UNSAT means there is no such word **of that length**; it says nothing beyond it.
