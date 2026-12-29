If `G1` and `G2` are two formal grammars, one approach to deciding if there is a 
string of length at most `k` that belongs to `L(G1)` and not `L(G2)`, or viceversa 
(i.e. solving bounded language equivalence) is using suitable SAT encodings, as
in [Analyzing Context-Free Grammars Using an Incremental SAT Solver](https://dl.acm.org/doi/10.1007/978-3-540-70583-3_34).

The code in this repository implements the encodings in that paper, and
provides encodings for solving similar decision problems with Parsing 
Expression Grammars.

The encodings perform poorly, and may take 200s or time out for relatively low `k`
when testing equivalence between large, realistic grammars (for CFGs, this is in
agreement with the reviews assessing the performance of `CFGAnalyzer`).

The grammars used to benchmark the encodings included CFGs for C and SQLite.
The grammar for Python 3.8 (which has no left-recursive rules) and the new
Python PEG were used for testing PEG equivalence (with and without bounded
left recursion).

At least with these encodings, grounding is fast (it takes way less than 15 seconds,
9-10 generally), but solving is slow.

Claude fixed a few bugs in manual drafts, checked that the encodings agreed
with actual parsers (pegen and a custom Earley parser implementation), and
verified in Lean (allegedly) that the PEG encodings were equivalent to the
CFG semantics in a paper by Medeiros.

It was a quick test for something I've wanted to try for ages, and it's not
something very serious. However, it may be relevant for the discussion in
my future/potential undergrad thesis, so I wanted to keep it somewhere.
