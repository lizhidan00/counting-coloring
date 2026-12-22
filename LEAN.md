# Lean verification

[`CountingColoring.Exec.correct`](CountingColoring/Executable.lean) proves
finite termination and one-sided accuracy for an executable, rational
estimator. [`LocalEstimates.estimator`](CountingColoring/Reduction.lean)
reduces the size-independent radius, output width and polynomial work
estimates to explicit finite-graph hypotheses. **A polynomial running time at $q\ge 1.44D$ remains
unproved in Lean.** The fallback radius can include the entire graph.

## Reproduce the checks

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json)
pins Mathlib and its dependencies. With Elan installed, run the following
commands at the repository root.

```sh
lake exe cache get
make lean
```

The first command downloads Mathlib's compiled cache for a fresh checkout.
The second builds [the library](CountingColoring.lean) and runs
[the axiom audit](Audit.lean). The audit traverses the transitive dependencies
of theorem declarations in the imported `CountingColoring` namespace, including
generated declarations. It fails on any axiom outside `propext`,
`Classical.choice` and `Quot.sound`. The finite sign test `Deletion.grid` uses
kernel reduction and has no axiom dependencies. The audit also prints the
dependencies of selected results. The final command runs
[executable tests](ExecutableTest.lean) on the empty graph and a single
edge. The first build also checks the four-variable subdivision in the
kernel. This can take several minutes. To inspect an individual statement,
create a file containing the commands below and run `lake env lean` on it.

```lean
import CountingColoring
#check CountingColoring.Exec.correct
#check CountingColoring.LocalEstimates.estimator
#print CountingColoring.Cavity.Inputs
#check CountingColoring.Adaptive.correct
#check CountingColoring.Adaptive.uniform_index
#print CountingColoring.Program.Good
#print CountingColoring.Separation.TVBound
#print axioms CountingColoring.Deletion.polynomial_negative
```

## What the counting theorem says

Let $G$ be a simple graph on $n$ vertices with degree at most $D$, let
$q>D$ be an integer, and let $0<\varepsilon\le 1$. Write $Z$ for the
cardinality of the finite set of proper $q$-colorings. Given any one
such coloring, the procedure uses its successive colors as pins.
`Adaptive.feasible` proves that a witness exists. The chosen depth is
the least nonnegative integer $d$ satisfying
$4nB\le 2^d\varepsilon$, where $s=q-D$,
$b=q^{-1}(s/(s+1))^D$ and $B=1/(sb)$.

At index $k$ the procedure tries radius $k+2$. It takes the first
index with $Z_+\le(1+\varepsilon)Z_-$ and returns $Z_+$.
`Adaptive.correct` proves that this index is at most $n$ and that

$$
Z\le Z_+\le(1+\varepsilon)Z.
$$

This statement uses no decay assumption. At radius $n+2$ every sphere
is empty, so every interior can be treated by exact enumeration.
`Adaptive.uniform_index` gives a different guarantee. For fixed
$D>0,q>D,C\ge0$ and integer $\ell>0$, it supplies an index $k$
independent of the graph, $n$ and $\varepsilon$. The search succeeds
by that index **if**, at radius $k+2$, every feasible query and further
reachable sphere prefix satisfies

$$
\sum_{i\in J}\operatorname{TV}(\mu_i^{\tau,v=a},\mu_i^\tau)
\le C\,2^{-\lfloor(k+1)/\ell\rfloor}.
$$

Here $J$ consists of the remaining sphere sites. `Separation.TVBound`
uses explicit ratios of coloring counts for both measures. Previously
pinned sites may stay in the sphere and have deterministic marginals.
The uniform inequality is a hypothesis. The verification does not
derive it from $q\ge 1.44D$.

## Proof guide

All names below are relative to `CountingColoring`.

| Source | Result and scope |
| --- | --- |
| [Colorings](CountingColoring/Colorings.lean), [Pins](CountingColoring/Pins.lean), [Margins](CountingColoring/Margins.lean) | Greedy extension of legal pins, the exact product rule, conditioning by list restriction, and the two marginal bounds for integer slack. The recoloring proof first uses the actual number of unpinned neighbors. |
| [Balls](CountingColoring/Balls.lean), [Separation](CountingColoring/Separation.lean) | Breadth-first spheres separate the graph, have size at most $D^R$, and eventually vanish. Splicing proves the interior/exterior count factorization and identifies both tilted and unconditioned child laws. |
| [Sphere](CountingColoring/Sphere.lean) | Feasibility of the true law, homogeneous constraints at zero mass, the Bayes drift identity, harmonic accumulation and contraction. The proof selects a remaining site of at most average influence. `transport_decay` iterates a supplied transport recurrence. |
| [Counting](CountingColoring/Counting.lean), [Recursion](CountingColoring/Recursion.lean) | Error propagation through extrema and clipping. A finite product estimate proves the depth bound and the stopping test. |
| [Program](CountingColoring/Program.lean), [Adaptive](CountingColoring/Adaptive.lean) | `Program.run_trace` constructs the recursive certificate from actual pinned queries. `Program.stop` proves sound early stopping. `Program.count` proves the test passes under `Program.Good`. `Adaptive.correct` and `Adaptive.uniform_index` specialize to ordinary colorings. |
| [Response](CountingColoring/Response.lean) | Centering, tilting, the effect of banning a color and the square-root estimate. `no_large_witness` uses explicit comparison errors, a star inequality and a single-layer bound. |
| [Palette](CountingColoring/Palette.lean) | The logarithmic profile and a finite second-moment argument. `derivative_of_moments` proves nonnegativity of the derivative expression assuming the moment identities and profile inequalities. |
| [Deletion](CountingColoring/Deletion.lean), [Kernel](CountingColoring/Kernel.lean), [Squares](CountingColoring/Squares.lean), [Polynomial](CountingColoring/Polynomial.lean) | The first-level correction, finite summation by parts, tail error and all 120 polynomial signs. `flow_from_transitions` derives the cost bound from the size recurrence, level totals and local transition inequalities. |
| [EmptySet](CountingColoring/EmptySet.lean) | Projection moments, flow telescoping and the empty-set estimate from local mass and generator identities, flow balance and the cost inequality. |
| [Poisson](CountingColoring/Poisson.lean), [Inverse](CountingColoring/Inverse.lean) | Mixed-energy identity, covariance row identity, weighted maximum and palette averaging. The inverse bound uses the diagonal witness and the star estimate with margin $1999/2000$. |

### An independent check of Lemma 5.1

For $1\le h\le j\le15$, `ev_rectangle` identifies the integer polynomial
constructed in Lean with $-M P_{hj}$ for
$M=500000\cdot30!\cdot(15!)^2$. At each Horner step the checker removes
a nonnegative multiple of a square $(bx-a)^2$ and a nonnegative multiple
of $x^2$, retaining an affine lower bound. `Squares.sound` proves the
checker correct. Applying it to $-M P_{hj}-1$ proves strict negativity
for **all $x\ge0$**. The tail estimate in the deletion argument still
requires $x\le5/2$. No polynomial coefficients are imported from Python.

## From an input graph to a rational count

[Greedy](CountingColoring/Greedy.lean) constructs a witness.
[LocalEnumeration](CountingColoring/LocalEnumeration.lean) counts compatible
interior assignments and checks feasibility locally. The executable
[Fourier–Motzkin solver](CountingColoring/Elimination.lean) projects rational
constraints, preserving exact real feasibility. [RationalNode](CountingColoring/RationalNode.lean)
identifies the extrema. [Executable](CountingColoring/Executable.lean)
implements the recursion with partial assignments, rational comparisons
and a search for the first passing radius. `Exec.correct` holds for all
$q>D$ with rational tolerance in $(0,1]$.

[Transport](CountingColoring/Transport.lean), [TransportTV](CountingColoring/TransportTV.lean)
and [TransportLists](CountingColoring/TransportLists.lean) prove the
implication from uniform responses on list instances to a fixed working
radius. The proof sums conditional expectations over disjoint shells.
[Complexity](CountingColoring/Complexity.lean) and [Estimator](CountingColoring/Estimator.lean)
give explicit depth, call count, bit width and work bounds under a
response bound. The work statement uses a tabulation model with
polynomial local charges. [Memo](CountingColoring/Memo.lean) implements
the tabulation, [TableauWidth](CountingColoring/TableauWidth.lean)
bounds intermediate coefficients, and [MeasuredTime](CountingColoring/MeasuredTime.lean)
proves `Memo.polynomial_of_responses`. The work bound applies to the
specified dense-table and rational arithmetic cost model. It does
not measure Lean VM instructions.

## Analytic estimates

- [CavityGraph](CountingColoring/CavityGraph.lean) and
  [CavityTree](CountingColoring/CavityTree.lean) compare the actual
  coloring and hard-core recursions. The finite argument bounds the
  errors uniformly in the depth of the tree, under one-step stability.
  [CavityList](CountingColoring/CavityList.lean) proves the response
  bound by induction on total degree, assuming the finite `Cavity.Inputs`.
- [HardCore](CountingColoring/HardCore.lean), [Shape](CountingColoring/Shape.lean),
  [Activity](CountingColoring/Activity.lean) and [Flow](CountingColoring/Flow.lean)
  prove $\log Z\le\sum_i p_i f(S_i)$ on finite graphs with
  nonnegative activities and $S_i\le 4$. A compact minimum argument
  applied to the gap times $\exp(-\sum_i\lambda_i)$ avoids solving an ODE.
- [Certificate](CountingColoring/Certificate.lean) proves the full
  four-variable inequality (6.2) by exact subdivision. The independent
  Lean proof uses [rational bounds](CountingColoring/Pade.lean) on the
  exponential and logarithm with their errors certified by differentiation.
  [BoxSound](CountingColoring/BoxSound.lean) connects the integer comparisons
  to all real points of each box. [Grid](CountingColoring/Grid.lean) joins
  1,338 subtrees checked by `decide +kernel`. This computation reads no
  Python output. [Star](CountingColoring/Star.lean) transfers $999/1000$
  to $1999/2000$ allowing explicit errors of $10^{-6}$.

- [SiteLaw](CountingColoring/SiteLaw.lean) counts fibers of the deletion
  map. [Tilt](CountingColoring/Tilt.lean) and [SiteEstimate](CountingColoring/SiteEstimate.lean)
  control its inverse-availability tilt by projected moments.
  Together with [CavityStability](CountingColoring/CavityStability.lean)
  this proves `Cavity.shifts_threshold` at every reachable state.
- [HardCoreFlow](CountingColoring/HardCoreFlow.lean) constructs the
  deletion flow. [GeneratorEmpty](CountingColoring/GeneratorEmpty.lean)
  proves the empty-set inequality and [CavityStar](CountingColoring/CavityStar.lean)
  reduces the star estimate to the palette and partition-function bounds.
  [IndepTail](CountingColoring/IndepTail.lean) controls independent-set
  weights from a bound on the weighted nonedge pairs.

## Open obligations

The reduction still has an explicit premise, `LocalEstimates`.
The center palette estimate and the bound on the empty-set coefficient
for each exterior need to be connected to the finite star parameters.
The final assembly must give constants uniform in the number of vertices.
