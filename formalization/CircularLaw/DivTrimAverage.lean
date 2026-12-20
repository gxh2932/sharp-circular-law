import CircularLaw.DivTrimSpace

/-!
# A seeded unit vector of small mass on the sample
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

variable {s n N d k R : ℕ} {z : ℂ}
  {V W : Submodule ℂ (EuclideanSpace ℂ (Fin s))}

theorem leverage_basis (B : OrthonormalBasis (Fin R) ℂ W) (i : Fin s) :
    (∑ j, ‖(B j).val i‖^2) = leverage W i ^ 2 := by
  change basisCoordinateEnergy B i = _
  rw [basis_coordinate_energy_eq_projection, show (fun a b : Fin s => propDecidable (a=b)) =
    instDecidableEqFin s from Subsingleton.elim _ _]
  rfl

theorem trim_average (I : Finset (Fin s)) (hW : W ≤ V)
    (hw : ∀ v ∈ W, ∀ i ∈ heavySet V (weightLevel n k) ∩ I, v i = 0)
    (B : OrthonormalBasis (Fin R) ℂ W) :
    (∑ j, ‖mask I (B j).val‖^2) ≤ (s:ℝ) * damp n k ^ 20 := by
  have hh (i : Fin s) (hi : i ∈ I) : (∑ j, ‖(B j).val i‖^2) ≤ damp n k^20 := by
    by_cases he : i ∈ heavySet V (weightLevel n k)
    · have hz (j : Fin R) := hw (B j).val (B j).property i (Finset.mem_inter.mpr ⟨he,hi⟩)
      simp only [hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_const_zero]
      exact pow_nonneg (damp_pos _ _).le _
    have hb : leverage W i ≤ damp n k^10 := by
      have hu := le_of_not_ge (show ¬2*weightLevel n k ≤ leverage V i from
        fun ha => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
      have hl : leverage W i ≤ leverage V i := projection_mono hW _
      unfold weightLevel at hu
      linarith
    rw [leverage_basis,show 20 = 10*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  simp_rw [mask_energy]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum hh).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using Finset.card_le_univ I))
    (pow_nonneg (damp_pos _ _).le _)

theorem Stage.mass_budget (h : Stage n N s d k z) (hR : k ≤ 128 * R) :
    (s:ℝ) * damp n k ^ 20 ≤ (R:ℝ) * (damp n k ^ 5)^2 := by
  have hs : (s:ℝ) ≤ n := by exact_mod_cast h.rows.trans h.population
  have hk : (k:ℝ) ≤ 128 * R := by exact_mod_cast hR
  have hw := damp_pos n k
  have he : damp n k ^ 10 ≤ damp n k := by
    simpa using pow_le_pow_of_le_one hw.le (damp_le n k) (by decide : (1:ℕ) ≤ 10)
  have hu := mul_le_mul hs he (by positivity) (by positivity)
  rw [show 20 = 10+10 by decide,pow_add,← pow_mul,← mul_assoc]
  have hl : 0 ≤ (n:ℝ)*damp n k := by positivity
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hw.le 10)
  linarith only [hu,hk,h.toScale.reserve_light,hl]

theorem Stage.light_seed (h : Stage n N s d k z) (I : Finset (Fin s))
    (hW : W ≤ V) (hR : k ≤ 128 * Module.finrank ℂ W)
    (hw : ∀ v ∈ W, ∀ i ∈ heavySet V (weightLevel n k) ∩ I, v i = 0) :
    ∃ v ∈ W, ‖v‖ = 1 ∧ seed k ≤ (coordinateSpreadSet v (seedLevel N (seed k))).card ∧
      ‖mask I v‖ ≤ damp n k ^ 5 := by
  obtain ⟨B,hB⟩ := h.basis_seed h.rows W hR
  have hpos : 0 < Module.finrank ℂ W := by have := h.large; omega
  letI : Nonempty (Fin (Module.finrank ℂ W)) := ⟨⟨0,hpos⟩⟩
  have he := (trim_average I hW hw B).trans (h.mass_budget hR)
  have ha : (∑ j, ‖mask I (B j).val‖^2) ≤
      ∑ _j : Fin (Module.finrank ℂ W), (damp n k ^ 5)^2 := by simpa using he
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty ha
  exact ⟨(B j).val,(B j).property,B.norm_eq_one j,hB j,
    le_of_sq_le_sq hj (pow_nonneg (damp_pos _ _).le _)⟩

end Divergent

end CircularLaw
