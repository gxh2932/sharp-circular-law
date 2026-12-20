import CircularLaw.DenseExchange
import CircularLaw.SpectralRescalingBound

/-!
# Reflection of the disk law and the finite contribution of one exchanged root
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

open scoped ENNReal

theorem disk_reflect (f : ℂ → ℝ) :
    (∫ z, f (-z) ∂circularMeasure) = ∫ z, f z ∂circularMeasure := by
  let S := Metric.closedBall (0 : ℂ) 1
  have hs : MeasurableSet S := measurableSet_closedBall
  have he : S.indicator (fun z => f (-z)) = fun z => S.indicator f (-z) := by
    funext z
    simp [Set.indicator, S, Metric.mem_closedBall, dist_zero_right]
  rw [circularMeasure, integral_smul_measure, integral_smul_measure,
      ← integral_indicator hs, ← integral_indicator hs, he, integral_neg_eq_self]

def reflect (f : BLTest) : BLTest :=
  ⟨fun z => f.val (-z), fun z => f.property.1 (-z), by
    simpa only [Function.comp_def, one_mul] using
      f.property.2.comp (isometry_neg (G := ℂ)).lipschitz⟩

variable {n : ℕ}

theorem distance_neg (A : Matrix (Fin n) (Fin n) ℂ) :
    boundedLipschitzDistance (empiricalSpectralMeasure (-A)) circularMeasure ≤
      boundedLipschitzDistance (empiricalSpectralMeasure A) circularMeasure := by
  apply iSup_le
  intro f
  refine le_trans ?_ (le_iSup (fun g : BLTest =>
    ENNReal.ofReal |(∫ z, g.val z ∂empiricalSpectralMeasure A) - ∫ z, g.val z ∂circularMeasure|)
    (reflect f))
  change ENNReal.ofReal |(∫ z, f.val z ∂empiricalSpectralMeasure (-A)) - _| ≤
    ENNReal.ofReal |(∫ z, f.val (-z) ∂empiricalSpectralMeasure A) - ∫ z, f.val (-z) ∂circularMeasure|
  rw [← neg_one_smul ℂ A, empiricalSpectralMeasure_integral_smul, disk_reflect,
    empiricalSpectralMeasure_integral]
  simp only [neg_one_mul, le_refl]

theorem distance_one (A B : Matrix (Fin n) (Fin n) ℂ)
    {a b : ℂ} (h : A.charpoly.roots + {b} = B.charpoly.roots + {a}) :
    boundedLipschitzDistance (empiricalSpectralMeasure A) (empiricalSpectralMeasure B) ≤
      ENNReal.ofReal (2 / (n : ℝ)) := by
  apply iSup_le
  intro f
  have hs := congrArg (fun t : Multiset ℂ => (t.map f.val).sum) h
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_singleton] at hs
  apply ENNReal.ofReal_le_ofReal
  rw [empiricalSpectralMeasure_integral, empiricalSpectralMeasure_integral, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have he : (A.charpoly.roots.map f.val).sum - (B.charpoly.roots.map f.val).sum =
      f.val a - f.val b := by linarith
  rw [he]
  exact (abs_sub _ _).trans (by linarith [f.property.1 a, f.property.1 b])

end Dense

end CircularLaw
