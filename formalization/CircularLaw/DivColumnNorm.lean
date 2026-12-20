import CircularLaw.DivFreshNorm

/-!
# Unconditional norm control on an appended column
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

variable {n N s d k : ℕ} {z : ℂ}

def newColumn (j : Fin N) (x : Fin s → RowSlice N d) : EuclideanSpace ℂ (Fin s) :=
  WithLp.toLp 2 (fun i => rowEntry (x i) j)

theorem last_column (f : Fin (s+1) ↪ Fin N) (x : Fin (s+1) → RowSlice N d) (z : ℂ) :
    lastColumnVector ((sample f z x).submatrix Fin.castSucc id) =
      newColumn (f (Fin.last s)) (fun i : Fin s => x i.castSucc) := by
  ext i
  simp [lastColumnVector, sample_apply, newColumn]

theorem column_sq (j : Fin N) (x : Fin s → RowSlice N d) :
    ‖newColumn j x‖ ^ 2 =
      ∑ l ∈ ({j} : Finset (Fin N)),
        ((matrixColumnSupport (visible (Function.Embedding.refl _) x) l).card : ℝ) := by
  rw [Finset.sum_singleton, PiLp.norm_sq_eq_of_L2]
  simp only [newColumn, WithLp.ofLp_toLp, matrixColumnSupport, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : j ∈ (x i).val <;> simp [visible,rowEntry,hh]

theorem Stage.column_norm (h : Stage n N s d k z) (j : Fin N) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      cap d < floorRidge n d k + ‖newColumn j x‖) ≤ tiny := by
  have hh := visible_degree_tail (Function.Embedding.refl (Fin N))
    h.regime.population (by have := h.degree_visible; omega : d ≤ N) h.rows {j} ((d:ℝ)^2)
  rw [finiteUniformMeasure_real, Finset.card_singleton, Nat.cast_one, one_mul] at hh
  refine (uniformProbability_mono ?_).trans (hh.trans ?_)
  · intro x hx
    change (d:ℝ)^2 < _
    rw [← column_sq]
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    linarith only [h.toScale.floor_le_degree, h.cap_large,hx,Nat.cast_nonneg (α := ℝ) d]
  · have hd : (1000000000000 : ℝ) ≤ d := by exact_mod_cast h.enough
    calc
      _ ≤ Real.exp (-(d:ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.exp_one_lt_three,Nat.cast_nonneg (α := ℝ) d]
      _ ≤ tiny := by
        rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
        unfold tiny
        linarith only [hd,Real.add_one_le_exp (d:ℝ)]

end Divergent

end CircularLaw
