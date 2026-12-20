import CircularLaw.DivVisibleProjection
import CircularLaw.SliceResampling

/-!
# Uniform distance from the visible part of a fresh row to a large-codimension subspace
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix
variable {N M d r : ℕ}

def baseRadius (d : ℕ) := (ridge d)^3
def baseError (d : ℕ) :=
  rowDistanceTailConstant * Real.sqrt (d : ℝ) * Real.exp (-(1 / 1024) * baseRadius d ^ 2)

theorem baseRadius_pos (hd : 0 < d) : 0 < baseRadius d := pow_pos (ridge_pos hd) _

theorem baseError_nonneg (d : ℕ) : 0 ≤ baseError d := by
  unfold baseError rowDistanceTailConstant
  positivity

theorem base_projection (hd : 0 < d) (hdN : d ≤ N)
    (hr : 1 ≤ baseRadius d) (hQ : 256 * baseRadius d ^ 2 ≤ rowLogComparisonQ N d r)
    (f : Fin M ↪ Fin N) (V : Submodule ℂ (EuclideanSpace ℂ (Fin M)))
    (hV : r+1 ≤ Module.finrank ℂ V) (u : EuclideanSpace ℂ (Fin N)) :
    uniformProbability (fun x : RowSlice N d =>
      ‖V.starProjection (restrictVector f (rowSliceEuclideanRow x + u))‖ < baseRadius d) ≤
        baseError d := by
  obtain ⟨P,hP,ht,he⟩ := visible_contraction f V
  have hs : (r : ℝ) + 1 ≤ P.trace.re := ht.symm ▸ (by exact_mod_cast hV)
  have h1 : 1 ≤ rowLogComparisonQ N d r := by nlinarith
  have hm := regularizedDistanceMean_ge_sqrt_codimension_eighth hd hdN hP hs 0 u h1
  have hRoot : 16 * baseRadius d ≤ Real.sqrt (rowLogComparisonQ N d r) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    linarith
  have hh := regularizedDistance_slice_mean_tail hd hdN hP 0 u (baseRadius_pos hd)
  rw [rowSliceLaw, finiteUniformMeasure_real] at hh
  apply (uniformProbability_mono _).trans hh
  intro x hx
  have hid : regularizedDistance P 0 u (rowSliceEuclideanRow x) =
      ‖V.starProjection (restrictVector f (rowSliceEuclideanRow x + u))‖ := by
    rw [regularizedDistance, he, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hid]
  exact le_trans (by linarith) (neg_le_abs _)

theorem probability_resample {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i : ι) (E : (ι → α) → Prop) :
    uniformProbability E = finiteMean (fun x => uniformProbability (fun y => E (Function.update x i y))) := by
  rw [uniform_probability_update_average i]
  exact uniform_swap (fun y x => E (Function.update x i y))

theorem probability_resample_bound {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (E : (ι → α) → Prop) {p : ℝ}
    (h : ∀ x, uniformProbability (fun y => E (Function.update x i y)) ≤ p) :
    uniformProbability E ≤ p := by
  rw [probability_resample i]
  exact (finiteMean_mono h).trans_eq (finiteMean_const _)

end Divergent

end CircularLaw
