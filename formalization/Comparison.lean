import PlainModel
import SharpStatement

/-!
Each term must match the corresponding mathlib-only proposition by
definitional equality. No rewriting or conversion lemmas are supplied.
-/

namespace Comparison

theorem count : PlainModel.count := @SharpStatement.count
theorem positive_count : PlainModel.positive_count := @SharpStatement.positive_count
theorem sharp : PlainModel.sharp := @SharpStatement.sharp
theorem shifted : PlainModel.shifted := @SharpStatement.shifted
theorem singular : PlainModel.singular := @SharpStatement.singular
theorem sublinear_nullity : PlainModel.sublinear_nullity := @SharpStatement.sublinear_nullity
theorem aggregate : PlainModel.aggregate := @SharpStatement.aggregate
theorem sparse_loss : PlainModel.sparse_loss := @SharpStatement.sparse_loss
theorem sparse_loss_iff : PlainModel.sparse_loss_iff := @SharpStatement.sparse_loss_iff
theorem absolute : PlainModel.absolute := @SharpStatement.absolute
theorem sparse_aggregate : PlainModel.sparse_aggregate := @SharpStatement.sparse_aggregate
theorem variance_loss_iff : PlainModel.variance_loss_iff := @SharpStatement.variance_loss_iff
theorem sparse_absolute : PlainModel.sparse_absolute := @SharpStatement.sparse_absolute

#print axioms count
#print axioms positive_count
#print axioms sharp
#print axioms shifted
#print axioms singular
#print axioms sublinear_nullity
#print axioms aggregate
#print axioms sparse_loss
#print axioms sparse_loss_iff
#print axioms absolute
#print axioms sparse_aggregate
#print axioms variance_loss_iff
#print axioms sparse_absolute

end Comparison
