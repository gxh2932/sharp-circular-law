# Checking the sharp degree criterion in Lean

The [direct formulation](SharpStatement.lean) models a uniformly chosen
Boolean matrix by counting matrices with exactly $d$ ones per row. The
[statement guide](SHARP_STATEMENT_REVIEW.md) explains the 13 propositions.
[PlainModel.lean](PlainModel.lean) imports only mathlib. In
[Comparison.lean](Comparison.lean), the proof terms from the direct
formulation check against those propositions without conversion lemmas.

The proof guides, explanatory examples and other original documentation are
available under [CC BY 4.0](../LICENSE-MANUSCRIPT). The Lean sources and
verification scripts remain under [Apache 2.0](LICENSE). See the
[licensing notice](../COPYRIGHT.md) for the exact scope.

## Run the checks

Use Lean 4.28.0 through elan, Git, Bash and Python 3. The [toolchain](lean-toolchain)
and [dependency revisions](lake-manifest.json) are pinned. Start in this
`formalization` directory. The first run needs network access for dependencies
and can require substantial disk space and memory.

```sh
lake exe cache get
bash scripts/verify.sh
```

The [script](scripts/verify.sh) builds the library and checks the declaration
dependencies in [Audit.lean](Audit.lean). It compiles the direct model, the
mathlib-only version and the proof assignments, followed by the two focused
checks for [sampling](CaptureAudit.lean) and [negative-log tails](BernoulliAudit.lean).
It then runs Lean's kernel checker on the five review modules with their
imports available. Output goes into `.lake/verification/` by default.

## Additional kernel checks

To replay the project's declarations over compiled mathlib, use the
following command after the script.

```sh
LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/ReplayProject.lean
```

The [replay driver](scripts/ReplayProject.lean) reads the library and review
objects into a separate environment. It uses the replay procedure shipped
with Lean 4.28.0. Its executable entry point uses Lean's unsafe API for loading
compiled modules. No mathematical module imports the driver.

For the slower optional replay of the direct formulation and all of its
imports, including dependencies, use Lean's own command.

```sh
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose SharpStatement
```

## What to read

- [SharpCriterion](CircularLaw/SharpCriterion.lean) for the exact condition and fixed shifts.
- [ZeroColumns](CircularLaw/ZeroColumns.lean) and [IteratedLogExamples](CircularLaw/IteratedLogExamples.lean) for singular examples.
- [SublinearNullity](CircularLaw/SublinearNullity.lean) for the degree choice and kernel bound in Corollary 1.4.
- [LossCriterion](CircularLaw/LossCriterion.lean) for regularization.
- [Sparse case](DIVERGENT_PROOF.md) and [all densities](DENSE_PROOF.md) for the proof strategy.
- [Results and source locations](../research/divergent/REVIEW_MAP.md) and the [release checks](../verification/README.md) for scope and reproducibility.

Lean checks propositions with the given definitions. The written argument,
including estimates presented with different constants, still calls for
independent mathematical review.
