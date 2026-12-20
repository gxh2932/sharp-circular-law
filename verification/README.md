# Verification record for preprint v1.1

The [manuscript](../research/divergent/divergent.pdf) and the [proof index](../research/divergent/REVIEW_MAP.md)
cover 20 labeled results. The [direct statements](../formalization/SHARP_STATEMENT_REVIEW.md)
provide 13 checks in a counting model, including two facts about sample size and
the conclusions of Theorem 10.1 for each of its two normalizations.
These counts refer to different things.

## What was run

| Check | Result |
|---|---|
| [Lake build](build.log) | Succeeded with pinned dependencies and cached objects for the unchanged modules. The job count includes dependencies and cache hits. |
| [Axiom audit](Audit.log) | 12,944 declarations including generated helpers in the library namespace. The allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. |
| [Direct counting formulation](SharpStatement.log) | All 13 checks passed, including the complex kernel bound in Corollary 1.4 and explicit determinant-zero events. |
| [Comparison](Comparison.log) | Every proof term checked against its counterpart in [PlainModel](../formalization/PlainModel.lean), which imports Mathlib alone. |
| [Sampling](CaptureAudit.log) and [Bernoulli cutoff](BernoulliAudit.log) | The separate checks for Lemma 8.2 and the fixed-cutoff input of Sections 9 and 10 passed. |
| [Targeted kernel replay](replay.log) | Lean replayed the five review modules against their imports. |
| [Project kernel replay](project-replay.log) | Lean replayed 13,112 declarations in 1,135 modules over compiled mathlib. The count includes the library entry point and the five review modules. |

## Scope of the evidence

The 1,128 library files carried over from v1.0 under `CircularLaw/` match
the corresponding Lean sources in its deposit archive byte for byte.
The new [SublinearNullity module](../formalization/CircularLaw/SublinearNullity.lean)
proves Corollary 1.4. It chooses the degree as a function of the target sequence
and bounds the complex nullity of the original matrix. The direct check
uses Boolean matrices with a prescribed number of ones in each row.

Lake reused cached objects for unchanged modules. The build included the new
module, the updated entry point and the review modules. The informational
tactic suggestion in the build log comes from an unchanged cached module.
Lean's kernel replay checked the project against the pinned, compiled Mathlib
environment. The optional replay of all dependencies from an empty kernel
environment was not repeated for this edition.

These checks do not establish priority, replace peer review or certify
every sentence of the mathematical exposition. The [proof map](../research/divergent/REVIEW_MAP.md)
explains where the presentation differs from the formal proof.

## Reproduction

Run `python3 verification/check_snapshot.py` from the root of the extracted
archive to verify the [manifest](../SHA256SUMS), recorded checks, statement
locations and local links. This command uses only the Python standard library.
Run it before recompiling the PDF, since TeX can change timestamps even
when the rendered text is unchanged. For the Lean checks, follow the
[reproduction instructions](../formalization/README.md).
