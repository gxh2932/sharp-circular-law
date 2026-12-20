import CircularLaw.DivCapturedVector

/-!
# Transferring the sampled subspace estimate from a reference matrix
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {s n N d k : ℕ} {z : ℂ}

theorem damp_target (hd : 0 < d) : damp n k ≤ target n d (jump*k) := by
  have hb : 1 ≤ bulk d := by
    apply (Real.log_le_log_iff (by norm_num) (bulk_pos hd)).mp
    rw [Real.log_one, log_bulk hd]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hd)) (by norm_num)
  unfold target
  split
  · exact le_mul_of_one_le_left (damp_pos n k).le hb
  exact (damp_le _ _).trans hb

namespace Stage

theorem transfer_image (h : Stage n N s d k z) (A B : Matrix (Fin s) (Fin s) ℂ)
    (I : Finset (Fin s)) (hQ : ∀ i ∉ I, ∀ j, (Bᴴ-Aᴴ) j i = 0)
    (hE : squareMatrixEnergy (Bᴴ-Aᴴ) ≤ 4*(s:ℝ)*d)
    (v : EuclideanSpace ℂ (Fin s)) (ha : ‖Aᴴ.toEuclideanLin v‖ ≤ gate n k)
    (hm : ‖mask I v‖ ≤ damp n k ^ 5) (hs : seed k ≤ s)
    (hv : mask I v ∈ tailSpace (Bᴴ-Aᴴ) hs) :
    ‖Bᴴ.toEuclideanLin v‖ ≤ 2*damp n k ^ 4 := by
  let Q := Bᴴ-Aᴴ
  have hw := damp_pos n k
  have h₁ : ‖Q.toEuclideanLin v‖ ≤ damp n k ^ 4 := by
    rw [← mask_preserves Q I hQ v]
    apply le_of_mul_le_mul_left _ hw
    refine (mul_le_mul_of_nonneg_left (leading_row_kernel_image_le_scale Q hs _ hv) hw.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul (h.switch_scale Q hE) hm (norm_nonneg _) (by norm_num)).trans_eq
      (by ring)
  have h₂ : gate n k ≤ damp n k ^ 4 :=
    pow_le_pow_of_le_one hw.le (damp_le n k) (by decide : (4:ℕ) ≤ 32)
  have he : Bᴴ.toEuclideanLin v = Q.toEuclideanLin v + Aᴴ.toEuclideanLin v := by
    rw [← LinearMap.add_apply,← map_add, show Q + Aᴴ = Bᴴ by unfold Q; abel]
  rw [he]
  exact (norm_add_le _ _).trans (by linarith only [h₁,h₂,ha])

theorem rich_of_reference (h : Stage n N s d k z) (A B : Matrix (Fin s) (Fin s) ℂ)
    (I : Finset (Fin s)) (hQ : ∀ i ∉ I, ∀ j, (Bᴴ-Aᴴ) j i = 0)
    (hE : squareMatrixEnergy (Bᴴ-Aᴴ) ≤ 4*(s:ℝ)*d)
    (hW : stepWide Aᴴ {0} n N k) (hsv : sv Aᴴ (s-reserve k) < gate n k)
    (hB : Above B (jump*k) (target n d (jump*k)))
    (hc : Captures (referencePlane B (jump*k)) (boxLevel n N k) N k I) :
    rich A n k I := by
  by_contra hfew
  let V := tailSpace Aᴴ (Nat.sub_le s (reserve k))
  let F := focus A n k ∩ I
  have hs : seed k ≤ s := by
    have := h.reserve_le
    unfold reserve at this
    unfold seed
    omega
  obtain ⟨W,hWv,hD,hZ,hK⟩ := trim V I F (Bᴴ-Aᴴ) hs
  have hR : k ≤ 128 * Module.finrank ℂ W := by
    have hr : reserve k ≤ Module.finrank ℂ V := le_trans
      (show reserve k ≤ s-(s-reserve k) by have := h.reserve_le; omega) (tailSpace_dim Aᴴ _)
    change ¬k ≤ 512 * F.card at hfew
    have := h.reserve_lower
    unfold seed at hD
    omega
  obtain ⟨v,hv,hu,hseed,hm⟩ := h.light_seed I hWv hR hZ
  have hwide := wide_unit hW hsv (hWv hv) hu hseed 0 (Set.mem_singleton _)
  rw [deviations_zero] at hwide
  have ha := leading_row_kernel_image_le_scale Aᴴ _ v (hWv hv)
  rw [hu,mul_one] at ha
  have hb := h.transfer_image A B I hQ hE v (ha.trans hsv.le) hm hs (hK v hv)
  have ht := damp_target (n := n) (k := k) h.regime.pos
  obtain ⟨y,hy,he⟩ := reference_close B ((damp_pos _ _).trans_le ht) hB v
  apply h.capture_impossible I _ hc v hwide hm hy
  apply le_of_mul_le_mul_left _ (damp_pos n k)
  exact ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans he).trans (hb.trans_eq (by ring))

end Stage

end Divergent

end CircularLaw
