import CircularLaw.DivStageBasis

/-!
# The fresh row hits every required right singular subspace with high probability
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

namespace Stage

variable {n N s d k R : ℕ} {z : ℂ}

theorem projection_radius (h : Stage n N s d k z) (hR : k ≤ 128 * R) :
    gate n k ^ 2 ≤ (R : ℝ) * (damp n k / 2 / Real.sqrt N) ^ 2 / 2 := by
  have hN := h.regime.population
  have ha := damp_pos n k
  have hb : 8 * (N : ℝ) * damp n k ≤ R := by
    have hh : (k : ℝ) ≤ 128 * R := by exact_mod_cast hR
    have he := mul_le_mul_of_nonneg_right (show (N : ℝ) ≤ n by exact_mod_cast h.population) ha.le
    linarith only [hh, h.toScale.reserve_light, he, show 0 ≤ (n : ℝ)*damp n k by positivity]
  have hu : gate n k ^ 2 ≤ damp n k ^ 3 := by
    unfold gate
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ha.le (damp_le n k) (by decide)
  rw [div_pow,Real.sq_sqrt (by positivity)]
  apply hu.trans
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (damp n k))]

theorem fresh_probe (h : Stage n N s d k z)
    (f : Fin (s+1) ↪ Fin N) (u : EuclideanSpace ℂ (Fin (s+1)))
    (A : Matrix (Fin s) (Fin (s+1)) ℂ)
    (hW : stepWide A Set.univ n N k)
    (hp : 2 * (sliceSmallBallDegreeConstant beta / Real.sqrt d) ≤ tiny) :
    uniformProbability (fun x : RowSlice N d =>
      probeFailure A (reserve k) (gate n k) (fresh f u x)) ≤ tiny := by
  let V := tailSpace A (Nat.sub_le s (reserve k))
  let R := Module.finrank ℂ V
  have hR : k ≤ 128 * R := by
    have he : s+1-(s-reserve k) ≤ R := tailSpace_dim A _
    have := h.reserve_lower
    have := h.reserve_le
    omega
  have hr : 0 < R := by have := h.large; omega
  obtain ⟨B,hB⟩ := h.basis_seed (by simpa using Fintype.card_le_of_injective _ f.injective) V hR
  by_cases hsv : sv A (s-reserve k) < gate n k
  · let t := damp n k / 2 / Real.sqrt N
    have ht : 0 < t := by have := damp_pos n k; have := h.regime.population; unfold t; positivity
    let E (j : Fin R) (x : RowSlice N d) := ‖⟪(B j).val,fresh f u x⟫_ℂ‖ ≤ t
    have hq : ∀ j, uniformProbability (E j) ≤ sliceSmallBallDegreeConstant beta / Real.sqrt d := by
      intro j
      apply fresh_scalar f u (B j).val (damp_pos _ _) (by have := h.enough; omega)
        (by have := h.sparse; have := h.regime.population; have := h.reserve_lower; have := h.hidden; omega)
      intro c
      exact wide_unit hW hsv (B j).property (B.norm_eq_one j) (hB j) c (Set.mem_univ _)
    have hur := many_bad_probability E (show 0 < (1:ℝ)/2 by norm_num) hr hq
    refine (uniformProbability_mono ?_).trans (hur.trans (by linarith))
    intro x hx
    have he : (∑ j, ‖⟪(B j).val, fresh f u x⟫_ℂ‖^2) ≤ (Fintype.card (Fin R) : ℝ) * t^2 / 2 := by
      rw [← orthogonal_projection_basis_energy V B, Fintype.card_fin]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx.2.le _).trans (h.projection_radius hR)
    have hh := finite_small_coordinates_half_count _ ht he
    rw [Fintype.card_fin, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    rwa [show 1 / (2:ℝ) * R = (R:ℝ)/2 by ring]
  · simpa [probeFailure,hsv,uniformProbability] using tiny_pos.le

end Stage

end Divergent

end CircularLaw
