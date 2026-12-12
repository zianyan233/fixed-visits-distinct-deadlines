# Finite Pinwheel Scheduling with Distinct Deadlines and Four or More Visits

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25132532.svg)](https://doi.org/10.5281/zenodo.25132532)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · [Preprint](paper/main.pdf) · [Proof audit](verification/REVIEW.md)

For every fixed integer **k ≥ 4**, finite k-Visits is strongly NP-complete even when the deadlines are all distinct and each deadline d satisfies

> N/(2k) < d < 12N/5,

where N is the number of tasks. Each task must occur exactly k times. Its first visit and each subsequent gap must be at most d. The list fills all kN slots; there is no additional condition after the last visit.

This answers the higher-count complexity question raised in [Finite Pinwheel Scheduling](https://arxiv.org/abs/2507.11681v5) and [ICALP 2026, Article 122](https://doi.org/10.4230/LIPIcs.ICALP.2026.122). The specific three-visit conjecture is treated in the companion preprint *Three Visits with Distinct Deadlines Are Strongly NP-Complete*. This proof does not use that result.

## Proof in brief

A balanced numerical matching instance produces four disjoint groups of deadlines. Tight prefix counts force the penultimate and last visits of one group to realize the matching in any feasible schedule. Conversely, a matching gives a valid prefix. To complete it, selected arithmetic progressions of tasks get earlier clocks before sorting the remaining visits. An interval count proves that no gap is too long, for every fixed visit count.

The [formal theorem](lean/Result.lean) `MultiVisit.all_fixed` proves the construction's input/output equivalence, positivity, strict deadline bounds and output-size bound for every k ≥ 4. The starting [strong hardness theorem](https://doi.org/10.1016/j.orl.2008.05.004), bit complexity and membership in NP are justified in the [paper](paper/main.tex), not assumed by the formal proof.

## Reproduce

Python 3.10 or later, standard library only:

```sh
python3 -B verification/discrete.py
python3 -B verification/calendar_exact.py
python3 -B verification/generator_check.py
```

- [Discrete certificate](verification/discrete.py): exact rational bounds for each of the 492 small cells, plus the uniform large-cell estimate.
- [Calendar checks](verification/calendar_exact.py): five complete calendars totaling 17,350,912 slots, including a negative control. A nominal gap violation is not a proof of infeasibility.
- [Generator checks](verification/generator_check.py): eight independent comparisons of the emitted deadlines with the defining sets, covering 12,363,226 entries.
- [Recorded arithmetic output](verification/exact.log) and [generator output](verification/generator.log).

The [streaming constructor](verification/construct.py) accepts a JSON object with `k` and three internally distinct, nonempty, balanced lists `A, B, C` (summands A and B, targets C). It emits one deadline per line in ascending order. The example is intentionally small but already produces 336,284 deadlines.

```sh
printf '%s\n' '{"k":4,"A":[1],"B":[1],"C":[2]}' | python3 -B verification/construct.py | wc -l
```

For the full proof, use Lean and Mathlib v4.33.1, pinned in [lean/](lean/):

```sh
cd lean
lake exe cache get
lake build FixedVisits
```

[Cold build transcript](verification/clean.log): 17 source modules, warnings as errors, 44 named axiom checks. Standard axioms only. No finite test results are imported as assumptions.

**Scope.** This is a preprint, not an external peer-review decision. The complexity theorem is for fixed visit counts and a unary strongly hard source, not for unrestricted binary-encoded k or infinite pinwheel scheduling.

[MIT license](LICENSE) · [Citation metadata](CITATION.cff)
