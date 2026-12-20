import CircularLaw.DivFreshScalar
import CircularLaw.DivMinimumTransfer
import CircularLaw.BernoulliProjectionSmallBall

/-!
# Uniformly seeded bases for subspaces retaining a fraction of the rank
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix InnerProductSpace

namespace Stage

variable {n N s d k m : ℕ} {z : ℂ}

theorem reserve_le (h : Stage n N s d k z) : reserve k ≤ s := by
  have := h.hidden
  have := h.population
  have := h.half
  omega

theorem reserve_lower (h : Stage n N s d k z) : k ≤ 64 * reserve k := by
  have := h.large
  unfold reserve
  omega

theorem basis_seed (h : Stage n N s d k z) (hm : m ≤ N)
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin m))) (hV : k ≤ 128 * Module.finrank ℂ V) :
    ∃ B : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V, ∀ j,
      seed k ≤ (coordinateSpreadSet (B j : EuclideanSpace ℂ (Fin m)) (seedLevel N (seed k))).card := by
  let R := Module.finrank ℂ V
  have hR : R ≤ m := by simpa [R] using V.finrank_le
  have hr : 0 < R := by have := h.large; change k ≤ 128 * R at hV; omega
  have hm0 : 0 < m := by omega
  have hN : 0 < N := by omega
  have hseed : 4096 * seed k ≤ R := by
    change k ≤ 128 * R at hV
    unfold seed
    omega
  have hdr : (seed k : ℝ) ≤ R := by exact_mod_cast (show seed k ≤ R by omega)
  have hdN : (seed k : ℝ) ≤ N := by exact_mod_cast (show seed k ≤ N by omega)
  have hsq : (seed k : ℝ) ≤ Real.sqrt R * Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul hdr hdN (by positivity) (by positivity))
  have he : seedLevel N (seed k) ≤ Real.sqrt R / (64 * m) := by
    unfold seedLevel
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (Real.sqrt R * Real.sqrt N) * (64 * (N : ℝ)) := mul_le_mul hsq
        (by gcongr) (by positivity) (by positivity)
      _ = _ := by ring
  obtain ⟨B,hB⟩ := exists_subspace_uniform_coordinate_spread V hr
  refine ⟨B,fun j => ?_⟩
  have hb := hB j
  rw [Fintype.card_fin] at hb
  have hh : (seed k : ℝ) ≤ (R : ℝ)/4096 :=
    (le_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact_mod_cast hseed)
  refine le_trans (Nat.cast_le (α := ℝ) |>.mp (hh.trans hb)) (Finset.card_le_card ?_)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.trans (Finset.mem_filter.mp hi).2⟩

theorem wide_unit {M : ℕ}
    {A : Matrix (Fin s) (Fin M) ℂ} {C : Set ℂ} (hW : stepWide A C n N k)
    (hsv : sv A (s-reserve k) < gate n k)
    {v : EuclideanSpace ℂ (Fin M)} (hv : v ∈ tailSpace A (Nat.sub_le s (reserve k)))
    (hu : ‖v‖ = 1) (hs : seed k ≤ (coordinateSpreadSet v (seedLevel N (seed k))).card) :
    ∀ w ∈ C, wideSize N ≤ (deviations v w (damp n k / Real.sqrt N)).card := by
  apply hW v hs
  have he := leading_row_kernel_image_le_scale A _ v hv
  rw [hu, mul_one] at he
  exact pow_le_pow_left₀ (norm_nonneg _) (he.trans hsv.le) _

end Stage

end Divergent

end CircularLaw
