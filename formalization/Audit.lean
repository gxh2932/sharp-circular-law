import CircularLaw
import Lean.Util.CollectAxioms

#print axioms CircularLaw.circular_law_iff
#print axioms CircularLaw.circular_law_iff_both
#print axioms CircularLaw.sparse_circular_law_iff
#print axioms CircularLaw.shifted_log_determinant_limit
#print axioms CircularLaw.singular_circular_law
#print axioms CircularLaw.zero_columns_le_nullity
#print axioms CircularLaw.sublinear_nullity
#print axioms CircularLaw.iterated_log_singular_circular_law
#print axioms CircularLaw.Divergent.flat_obstruction
#print axioms CircularLaw.Void.variance
#print axioms CircularLaw.Dense.half_minimum_limit
#print axioms CircularLaw.Dense.lower_ranks
#print axioms CircularLaw.Dense.tail_limit
#print axioms CircularLaw.uniform_regularization_loss
#print axioms CircularLaw.regularization_loss_iff
#print axioms CircularLaw.singular_log_uniform_integrability

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let projectNamespace := Name.mkSimple "CircularLaw"
  let mut declarations := 0
  let mut theorems := 0
  -- Share the traversal state across declarations. Every dependency is
  -- still visited, but common mathlib proof trees are traversed only once.
  let mut auditState : CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    if projectNamespace.isPrefixOf name then
      declarations := declarations + 1
      if let .thmInfo _ := info then
        if name.getPrefix == projectNamespace then
          theorems := theorems + 1
      let (_, nextState) := ((CollectAxioms.collect name).run env).run auditState
      auditState := nextState
      for dependency in auditState.axioms do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
  logInfo m!"Axiom audit passed: {declarations} declarations including generated helpers; {theorems} named theorems."
