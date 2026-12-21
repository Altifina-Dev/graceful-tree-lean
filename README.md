# The Graceful Tree Conjecture for Large Trees

*A proof in Lean with cut and counting bounds*

**Frederic Folz** · Altifina Discovery Lab · 21 December 2026 · [Read the paper](manuscript/paper.pdf) · [Open the Lean proof](Cut.lean)

Label the vertices of a path alternately from the ends of the interval, in the order
$0, N, 1, N-1, \ldots$. The edge lengths run from $N$ down to $1$, and every edge
crosses the middle of the interval. How much of this pattern survives
when the path branches?

For every sufficiently large tree with $N$ edges and $f$ leaves, there is a
bijection of its vertices with $0,\ldots,N$ in which each length from $1$ to $N$
occurs once. Such a labeling is called graceful. One cut between consecutive
labels separates the endpoints of all but at most $4Cf^2/N$ edges, for
an absolute constant $C$. More precisely,
if $m$ counts the edges after suppressing vertices of degree two, the minimum
number of missed edges over all graceful labelings and cuts satisfies

$$
\sigma(T) \le C\frac{m^2}{N} \le 4C\frac{f^2}{N}.
$$

The proof gives no explicit threshold. The conjecture for all orders remains open.
The small-leaf corollary does hold at every order. When $f\le c\sqrt N$ for a
sufficiently small absolute $c$, a labeling exists in which every edge
crosses the cut.

Two further conclusions describe the choices in the construction.

* **Which edges miss the cut?** If $N\ge A_0m$ for a sufficiently large
  absolute $A_0$, the missed edges can form a matching of size $d$ with lengths
  $1,\ldots,d$. The cut agrees with a proper two-coloring at every leaf
  and branching vertex. On each maximal chain, the two sides contain
  equally many missed edges and have the same respective vertex counts
  as the two colors. In particular, the cut preserves the part sizes of
  the tree's bipartition.
* **How many labelings are there?** Count up to automorphisms of the tree.
  If $f=o(N)$, the number $G(T)$ of graceful labelings satisfies
  $\log G(T)\sim (N/2)\log(fN)$. When $f=N^{o(1)}$, the same leading term
  holds even if every edge must cross one cut.

## Where to start in Lean

[Cut.lean](Cut.lean) imports the complete development and prints the
statements and axiom dependencies of the main results. Its opening comment retains the paper's earlier
working title. Start with `Cut.rainbow_spanning` in [Graceful.lean](Cut/Graceful.lean).
It quantifies over every sufficiently large finite tree on an arbitrary
vertex type.

| Paper | Formal statement |
| --- | --- |
| Theorem 1.1 and the rainbow formulation | [`Cut.quantitative`, `Cut.cut_bounds`, `Cut.rainbow_spanning`](Cut/Graceful.lean) |
| Corollary 1.2 | [`Cut.alpha_small_leaves`, `Cut.alpha_subdivisions`](Cut/LongChains.lean) |
| Theorem 1.3 | [`Cut.Count.Sparse.graceful`](Cut/CountSharp.lean), [`Cut.Count.Sparse.common`](Cut/CountRemainder.lean), [`Cut.Count.subpolynomial`](Cut/CountResults.lean) |
| Proposition 1.4 | [`Cut.Count.balanced_chains`](Cut/CountUniform.lean) with [`FineLabel`](Cut/FineGraphBase.lean) |
| Section 17 | [`Cut.Spider.family`](Cut/SpiderFamily.lean) |
| Theorem 18.1 | [`uniform`](Cut/CountUniform.lean), [`upper_budget`](Cut/CountUpper.lean), [`Allows.lower`](Cut/CountRemainder.lean), [`Allows.agreement`](Cut/CountSharp.lean) |

The paper gives self-contained proofs. Some intermediate arguments in Lean
differ. For example, Lean counts displacement vectors using finite exponential
sums and uses a separate construction to count admissible matchings.

## Reproducing the proof

Install [elan](https://github.com/leanprover/elan) and run these commands
from the repository root in a fresh checkout.

```sh
lake exe cache get
lake build Cut
```

[lean-toolchain](lean-toolchain) selects Lean 4.24.0.
[The Lake manifest](lake-manifest.json) pins mathlib v4.24.0 and its
dependencies. The first command retrieves compiled dependencies.
The second checks all 1,142 project modules. To see the theorem statements
and axiom reports again after the build, run `lake env lean Cut.lean`.
The expected dependencies of the main theorems are `propext`,
`Classical.choice` and `Quot.sound`.

The [GitHub Actions workflow](.github/workflows/lean.yml) runs only on
manual dispatch. It fetches the subset of the mathlib cache used by the
proof and builds the same target.

An alternative [local replay](replay.py) works with a standalone, prebuilt
mathlib checkout containing its dependencies under `.lake/packages`.
Set `LEAN_BIN` to the Lean 4.24.0 compiler directory and `MATHLIB_DIR` to
that checkout. Run `python -B replay.py` with Python 3.9 or later.
It uses a fresh directory, checks that every file is reachable from
`Cut.lean` and treats warnings as errors. `CUT_JOBS` controls parallelism.

## Acknowledgments

The paper describes the earlier work it builds
on in Section 1. OpenAI's GPT-6 assisted in developing proofs, writing the
manuscript, formalizing the results and conducting internal reviews.
An independent human specialist has yet to review the argument. Lean checks
the formal statements. Whether those statements express the intended
mathematics also calls for human judgment.
