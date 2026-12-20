import CircularLaw.DivBlockMass
import CircularLaw.SingletonWitnessLower

/-!
# Sizes and inclusion probabilities for the block of unseen coordinates
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {N d k : ℕ}

namespace BlockReady

theorem ample (h : BlockReady N d k) :
    10^18 * intensity ≤ d ∧ 10^18 * intensity * massGoal ≤ d := by
  have hh := mul_pos intensity_pos massGoal_pos
  constructor <;> linarith only [intensity_pos,hh,h.degree]

theorem degree_pos (h : BlockReady N d k) : 0 < d := by
  have := intensity_pos
  exact_mod_cast (show (0:ℝ) < d by exact (by positivity : (0:ℝ) < 10^18 * intensity).trans_le h.ample.1)

theorem fits (h : BlockReady N d k) : 16*k ≤ N := by
  have hh := mul_le_mul_of_nonneg_right intensity_large (Nat.cast_nonneg (α := ℝ) k)
  exact_mod_cast (show 16*(k:ℝ) ≤ N by linarith only [h.room,hh])

theorem width (h : BlockReady N d k) : intensity * k ≤ (d:ℝ) * blockSize k d ∧
    (d:ℝ) * blockSize k d ≤ 2 * intensity * k := by
  have hd := h.degree_pos
  have hk := h.rank
  have hi := intensity_pos
  have hd' : (d:ℝ) ≤ k := by exact_mod_cast h.sparse
  have hk' := mul_le_mul_of_nonneg_right intensity_large (Nat.cast_nonneg (α := ℝ) k)
  constructor
  · rw [mul_comm (d:ℝ),← div_le_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · have he := Nat.ceil_lt_add_one (show 0 ≤ intensity * k / d by positivity)
    have ht := mul_lt_mul_of_pos_left he (show 0 < (d:ℝ) by positivity)
    rw [mul_add,mul_div_cancel₀ _ (by positivity),mul_one] at ht
    unfold blockSize
    linarith only [ht,hd',hk']

theorem width_le (h : BlockReady N d k) : 64 * blockSize k d ≤ k := by
  have hi := intensity_pos
  have he := mul_le_mul_of_nonneg_right h.ample.1 (Nat.cast_nonneg (α := ℝ) (blockSize k d))
  have hd : 0 ≤ intensity * blockSize k d := by positivity
  have hh : (64:ℝ) * blockSize k d ≤ k := by
    apply le_of_mul_le_mul_left _ hi
    linarith only [hd,he,h.width.2]
  exact_mod_cast hh

theorem cost (h : BlockReady N d k) : (blockSize k d:ℝ) * massGoal ≤ (k:ℝ) / 512 * tiny := by
  have hi := intensity_pos
  have hj := massGoal_pos
  have he := mul_le_mul_of_nonneg_right h.ample.2 (Nat.cast_nonneg (α := ℝ) (blockSize k d))
  unfold tiny
  apply le_of_mul_le_mul_left _ hi
  linarith only [he,h.width.2,show 0 ≤ intensity*k by positivity]

theorem touch_law (h : BlockReady N d k) (D : Finset (Fin N)) (hD : D.card = blockSize k d) :
    intensity * k / 2 ≤ uniformProbability (touch (d := d) D) * N ∧
      uniformProbability (touch (d := d) D) * N ≤ 2 * intensity * k := by
  have hn := h.fits
  have hd := h.sparse
  have hk := h.rank
  have hN : 2 ≤ N := by omega
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast h.degree_pos
  have htop : (d:ℝ) * D.card ≤ 2 * intensity * k := by rw [hD]; exact h.width.2
  have hlow : intensity * k ≤ (d:ℝ) * D.card := by rw [hD]; exact h.width.1
  have had : 1/2 ≤ 1 - ((d:ℝ)-1) * (D.card-1:ℝ) / (N-1:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ (by linarith)]
    linarith only [htop,h.room,hN',hd',Nat.cast_nonneg (α := ℝ) D.card]
  have hn0 : 0 < (N:ℝ) := by linarith
  constructor
  · rw [← div_le_iff₀ hn0]
    refine le_trans ?_ ((unique_row_witness_probability_lower hN h.degree_pos (by omega : d ≤ N)
      D D (Finset.Subset.refl _)).trans (uniformProbability_mono ?_))
    · have hh := mul_le_mul_of_nonneg_left had (show 0 ≤ (d:ℝ) * D.card / N by positivity)
      refine le_trans ?_ hh
      field_simp
      linarith only [hlow]
    · rintro x ⟨j,hj,hx⟩
      exact ⟨j,hj,(Finset.mem_inter.mp (hx.symm ▸ Finset.mem_singleton_self j)).1⟩
  exact ((le_div_iff₀ hn0).mp (row_slice_hit_set_probability h.degree_pos
    (by omega : d ≤ N) D)).trans htop

end BlockReady

end Divergent

end CircularLaw
