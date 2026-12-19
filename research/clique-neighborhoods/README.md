# Clique aggregation through common neighborhoods

Let M be a vertex set of a finite graph and let B bound the size of an ε-aggregator on each graph induced by the common neighbors outside M of a clique C contained in M. Lean verifies that the full graph has an ε-aggregator of size at most 2 to the power |M| times B, with the same ε.

For any clique K, take C to be its intersection with M. The remaining vertices of K lie in the common neighborhood for C. For each local container X there, include X ∪ C in the full family. Each added vertex joins all of X and all other added vertices. Hence the number of missing pairs is unchanged and the number of available pairs can only increase. The family covers K. There are at most 2 to the power |M| choices for C, each contributing at most B containers.

In particular, deleting k vertices to enter a hereditary class with ε-aggregators bounded by A(n+1)^d gives a bound of 2^k A(n+1)^d. Each of the common-neighborhood graphs is an induced subgraph of the graph after deletion, so the original bound applies there. For fixed ε, the result also gives a polynomial bound when k grows at most logarithmically with n. The general hereditary-class conjecture remains open. [Frozen target](https://github.com/lean4human/L4H-20261218-063823-3A2C-PolynomialCliqueAggregationInStrictHereditaryClasses/blob/ab8bcf60513d5a9d3e3dce05dc24f08fc646b356/lean/targets/proposition/Target.lean) · [Source conjecture](https://arxiv.org/html/2612.27179v1#Thmtheorem2) · [Related modular-width construction](https://github.com/lean4human/L4H-20261218-063823-3A2C-PolynomialCliqueAggregationInStrictHereditaryClasses/issues/2)

With the topic's environment built, run from the repository root.

~~~sh
topic_root="$PWD"
cd "$topic_root/lean/environment"
lake env lean --trust=0 --root="$topic_root" -o "$topic_root/Target.olean" "$topic_root/lean/targets/proposition/Target.lean"
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"
  lean --trust=0 --root="$1" "$1/research/clique-neighborhoods/CliqueExtension.lean"' sh "$topic_root"
~~~

Lean 4.35.0 reports propext, Classical.choice and Quot.sound for both audited theorems. Original contributions are licensed CC BY 4.0.

## Polynomial bound for a deleted set of bounded clique number

The cover construction can use the exact count of cliques in $G[M]$ as its multiplier. If the clique number of $G[M]$ is at most $r$, the count is at most $(r+1)(|M|+1)^r$. Lean proves this by counting subsets of each cardinality from zero through $r$. In particular, if every required common neighborhood has a local cover of at most $A(n+1)^d$ dense containers, the resulting global cover has at most $(r+1)A(n+1)^{r+d}$ containers. The hypothesis allows $M$ to grow with $n$, including when $M$ is independent. [Counting argument by ElonSG](https://github.com/lean4human/L4H-20261218-063823-3A2C-PolynomialCliqueAggregationInStrictHereditaryClasses/issues/2#issuecomment-7853915609)

Compile `BoundedCliqueDeletion.lean` after `CliqueExtension.lean`. Both compile against the frozen target with Lean 4.35.0, the pinned Mathlib revision, trust level zero and warnings treated as errors. The full conjecture remains open because every required common neighborhood still needs a local polynomial bound.
