import CircularLaw.DivReferencePlane
import CircularLaw.SquareSingularSecondMoment

/-!
# Energy and operator bounds for changes on a sampled set of rows
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix
variable {s n N M d k : ℕ} {z : ℂ}

theorem energy_switch (f : Fin s ↪ Fin N) (g : Fin s ↪ Fin M)
    (x : Fin s → RowSlice N d) (y : Fin s → RowSlice M d) (z : ℂ) :
    squareMatrixEnergy ((sample g z y)ᴴ - (sample f z x)ᴴ) ≤ 4 * (s:ℝ) * d := by
  have ht (i j : Fin s) :
      ‖((sample g z y)ᴴ - (sample f z x)ᴴ) j i‖^2 ≤
      2*‖rowEntry (y i) (g j)‖^2 + 2*‖rowEntry (x i) (f j)‖^2 := by
    rw [Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.conjTranspose_apply,← star_sub,norm_star,
      sample_apply,sample_apply,sub_sub_sub_cancel_right]
    have he := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (rowEntry (y i) (g j)) (rowEntry (x i) (f j))) 2
    linarith only [he, sq_nonneg (‖rowEntry (y i) (g j)‖ - ‖rowEntry (x i) (f j)‖)]
  unfold squareMatrixEnergy
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ _i : Fin s, 4 * (d:ℝ)) ?_ (by simp; ring_nf; exact le_rfl)
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.sum_le_sum (fun j _ => ht i j)).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [visible_energy f (x i),visible_energy g (y i)]

theorem sv_energy (Q : Matrix (Fin s) (Fin s) ℂ) {r : ℕ} (hr : r ≤ s) :
    (r:ℝ) * sv Q r ^ 2 ≤ squareMatrixEnergy Q := by
  rw [← square_singular_values_sum_sq,show (r:ℝ) * sv Q r ^ 2 =
    ∑ _i : Fin r, sv Q r ^ 2 by simp]
  refine subsum (Fin.castLEEmb hr) _ _ ?_ (fun i => sq_nonneg _)
  intro i
  rw [← sv_sq]
  exact pow_le_pow_left₀ (sv_nonneg _ _) (sv_antitone Q i.isLt.le) _

theorem Stage.switch_scale (h : Stage n N s d k z) (Q : Matrix (Fin s) (Fin s) ℂ)
    (hQ : squareMatrixEnergy Q ≤ 4*(s:ℝ)*d) :
    damp n k * sv Q (seed k) ≤ 1 := by
  have hs : (s:ℝ) ≤ n := by exact_mod_cast h.rows.trans h.population
  have hsk : seed k ≤ s := by
    have := h.reserve_le
    unfold reserve at this
    unfold seed
    omega
  have hh : (k:ℝ) ≤ 2000000 * seed k := by exact_mod_cast h.seed_low
  have hp : (0:ℝ) < seed k := by exact_mod_cast h.seed_pos
  have hw := damp_pos n k
  have hsmall : (damp n k)^2 ≤ damp n k := by simpa using
    (pow_le_pow_of_le_one hw.le (damp_le n k) (by decide : (1:ℕ) ≤ 2))
  have he := mul_le_mul hsmall ((sv_energy Q hsk).trans hQ)
    (by positivity) hw.le
  apply le_of_sq_le_sq _ (by norm_num)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_pow]
  have hsd := mul_le_mul_of_nonneg_right hs (show 0 ≤ (d:ℝ)*damp n k by positivity)
  linarith only [he,hsd,h.toScale.reserve_budget,hh,hp]

end Divergent

end CircularLaw
