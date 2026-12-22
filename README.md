# Counting proper colorings

[Read the paper (PDF)](counting-coloring.pdf) · [Open the LaTeX source](counting-coloring.tex) · [Python checks](research/) · [Lean verification](LEAN.md)

**Research draft for review.** The manuscript proposes a deterministic fully polynomial-time approximation scheme for counting proper $q$-colorings of any graph of maximum degree at most $D$, for sufficiently large fixed $D$ and fixed $q \ge 1.44D$. The estimate lies between the true count and $(1+\varepsilon)$ times that count. The polynomial exponent can depend on both $D$ and $q$.

The algorithm constructs a joint distribution on a separating sphere subject to recursive bounds on conditional marginals. The proof reduces the required uniform response estimate to a maximum-norm inverse bound for a sum of hard-core covariance matrices. The extension to $q \ge (1+\eta)D$ for every fixed $\eta>0$ remains open in this argument.

## Reading guide

- [Introduction](section/introduction.tex) states the result and outlines the proof.
- [Sphere recursion](section/sphere-recursion.tex) gives the program, the error analysis, the bit complexity and a list-coloring corollary.
- [Response comparison](section/response.tex) reduces the problem to hard-core covariances.
- [Available colors](section/palette.tex), [empty-set evaluation](section/empty-set.tex) and [inverse estimate](section/inverse.tex) give the analytic bounds.
- [Limitations](section/limitations.tex) treats smaller slack and a loss of information under truncated sphere constraints.
- [Appendix A](appendix/certificate.tex) and [Appendix B](appendix/implementation.tex) describe the arithmetic verification and counting tests.

## Build and verify

Run these commands at the repository root. The paper uses pdfLaTeX, BibTeX and latexmk. The scripts use Python 3.10 or newer with the standard library and assertions enabled.

```sh
make paper
make check
```

The first command builds `counting-coloring.pdf`. The second performs the following checks.

| Script | Scope |
| --- | --- |
| [certify_lfp_flow.py](research/certify_lfp_flow.py) | Checks the polynomial signs for 120 pairs on four intervals each and bounds the discarded tail. |
| [certify_general_lfp.py](research/certify_general_lfp.py) | Certifies the scalar upper bound $999/1000$ with directed integer rounding. See the [subdivision report](research/general-lfp-certificate.json). |
| [check_shell_trade.py](research/check_shell_trade.py) | Verifies three examples with matching strict marginals and different root objectives. |
| [check_general_lfp.py](research/check_general_lfp.py) | Checks 228 intervals on all 76 labeled graphs through four vertices, five adaptive examples, the five-cycle table and a forced radius increase. See the [counting report](research/general-lfp-tests.json). |

The checks cover the specified inequalities and finite examples. The analytic proof requires separate review.

### Lean 4

[The Lean proof guide](LEAN.md) explains the theorems, proof structure and cost model. For a fresh checkout with Elan, run `lake exe cache get` followed by `make lean`. This builds the [library](CountingColoring.lean) and runs the [axiom audit](Audit.lean).

[`CountingColoring.fptas`](CountingColoring/FPTAS.lean) proves the theorem for sufficiently large fixed $D$ and every fixed $q$ with $36D\le25q$. The [expanded statement and executable](CountingColoring/CountingTheorem.lean) give $Z\le\widehat Z\le(1+\varepsilon)Z$ for rational $0<\varepsilon<1$. The polynomial work bound uses an explicit [graph-query and rational arithmetic model](CountingColoring/Memo.lean). The [audit of intermediate computations](CountingColoring/RawWork.lean) includes unsuccessful radii and recursive linear programs. The proof includes the [four-variable inequality](CountingColoring/Certificate.lean) and derives the [uniform response bound](CountingColoring/UniformResponses.lean) used by the algorithm.

## Small example

Run `python3 -B research/general_lfp.py` or use the following code from the repository root.

```python
from fractions import Fraction
from research.general_lfp import estimate

edges = [(i, (i + 1) % 5) for i in range(5)]
answer = estimate(5, edges, 3, Fraction(1, 10))
print(answer["lower"], answer["upper"])
```

The returned interval is $[39424320/1331911, 19712160/649757]$ and contains the exact count $30$. The estimator returns the upper endpoint. The implementation is for ordinary colorings with $q>\Delta(G)$ and vertices numbered from $0$ to $n-1$. Use small instances. The sphere program can have exponentially many variables in the sphere size and may enumerate an entire component outside the stated contraction regime.
