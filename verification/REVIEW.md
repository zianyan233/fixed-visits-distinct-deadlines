# Proof and scope audit

This is a reproducibility checklist, not an external peer-review report. References [1]–[4] are those of [the preprint](../paper/main.pdf).

## Source and quantifiers

- The target is finite, with a constant per-task deadline for all visits. The index k counts visits, not tasks. In [1, Definition 4 and Section 7] and [2, Definition 2 and Sections 7–8], distinguish the question for k > 2 from Conjecture 62 at k = 3. The present theorem does not assume the latter.
- The source uses [3, Appendix, Corollary 8], strong hardness of numerical matching with target sums even on distinct integers. We weaken distinctness to within each set. Unbalanced inputs have no matching and may be replaced by the fixed balanced negative example in Section 1. No extra source regularity, density or hardness gap is needed.
- The finite visit set is the product of the deadline set with [1,k]. The slot map is onto [1,kN]. Its injectivity follows from equal cardinalities in `Schedule.inj`. All gap conditions in `Schedule` are for strictly increasing visits, including the first gap from zero but no terminal condition.
- The input has a positive bound L; the instance size is polynomial in the unary encoding for fixed k. No statement of polynomial cost in log L alone is required. NP membership uses a list of kN task labels, not a succinct schedule.

## Adversarial checks

| Potential loophole | Check |
|---|---|
| A witness hidden in the deadlines | `Input` contains only sets, cardinalities, bounds and balance. `kDeadlines` is computed without a plan. The reverse proof takes any three bijections for the nominal prefix via `Plan.available`. |
| Padding introduces false positives | `restrict_matches` recovers old targets using old summands only. The target sum offsets exactly equal the two summand offsets, including the +1 and the 36m correction. |
| Boundary holes when k is odd | `Scale.free_at` and `free_onto` count the final partial block. The first hole after the midpoint starts strictly above 2R + 15m. |
| A third slot displaced across the end of the prefix | A third slot moves only from a multiple of six to one less. W is divisible by six. `Data.full_late` checks both directions. |
| Circular use of schedule feasibility | `Plan.calendar` holds without a matching. Only `Plan.ready` requires matching; `Data.tight_cut` uses coverage alone. |
| An unpinned first visit at a multiple of three | `Data.rigid` uses 2f − 2 rather than 2f − 1 and the pinned predecessor f − 1. Its eligibility follows from divisibility of U and all Y by six. |
| Assuming all last visits stay in the short zone | `Data.zone_bound` uses only that the combined slots are distinct, after T and as numerous as the zone. Equality of both total bounds in `Data.reverse` forces the exact sets. |
| Load argument ignores key ties, endpoint terms or first tail gaps | `Traffic` charges the half-open integer spans and adds all ten progression costs per index. `Blueprint.compact` counts closed intervals, including ties. `Blueprint.head` exploits the multiple-of-six prefix end and is strict above 8R. `finish` separately checks the first tail gap and all subsequent gaps. |
| Numerical extrapolation | `Clock.short_bound` checks 492 cells with integer upward rounding. `Clock` also proves the unbounded case q ≥ 500 by inequalities; the total result is `MultiVisit.all_cells`. There is no floating-point step. |
| Missing output size restriction | `Data.deadline_ceiling`, `Data.deadline_floor` and `Source.deadline_properties` give both strict bounds and N < 6000 k³ L. The combined theorem `MultiVisit.all_fixed` needs only the input and k ≥ 4. |

## Replay boundary

The Lean theorem covers the reduction for arbitrary source sizes; the external source theorem and Turing cost argument remain conventional mathematics. The exact Python scripts independently check the counting certificate, five complete calendars and eight stream comparisons. Neither finite examples nor the control's failed nominal timetable substitute for the reverse implication.
