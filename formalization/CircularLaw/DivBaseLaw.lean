import CircularLaw.DivBaseBound

/-!
# Starting the rank induction at a degree-dependent fraction of the dimension
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def BaseReady (d : ℕ) := 10000 ≤ ridge d ∧ 32 * ridge d * baseError d ≤ 1

theorem eventually_base {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    ∀ᶠ n in atTop, BaseReady (d n) := by
  have he := (degree_power_exponential_decay d hd (by norm_num : (0 : ℝ) < 3/4)
    (by norm_num : (0 : ℝ) < 1/1024) (5/8)).const_mul (32 * rowDistanceTailConstant)
  rw [mul_zero] at he
  filter_upwards [(ridge_limit hd).eventually_ge_atTop 10000,
    he.eventually (gt_mem_nhds zero_lt_one), hd.eventually_gt_atTop 0] with n hr h hd'
  refine ⟨hr, le_trans (le_of_eq ?_) h.le⟩
  have h0 : 0 < (d n : ℝ) := by exact_mod_cast hd'
  have h1 : baseRadius (d n) ^ 2 = Real.rpow (d n : ℝ) (3/4) := by
    simp only [baseRadius, ridge, Real.rpow_eq_pow, ← Real.rpow_mul_natCast h0.le]
    norm_num
  have h2 : ridge (d n) * Real.sqrt (d n : ℝ) = Real.rpow (d n : ℝ) (5/8) := by
    rw [ridge, Real.rpow_eq_pow, Real.sqrt_eq_rpow, ← Real.rpow_add h0, Real.rpow_eq_pow]
    norm_num
  rw [baseError, h1, ← h2]
  ring

theorem base_law {n M N d k : ℕ} (hd : 0 < d) (hdN : 2*d ≤ N) (hN : N ≤ n)
    (hB : BaseReady d) (hk : bulkRank n d ≤ k) (hk' : 32 ≤ k) (hkM : k ≤ M)
    (f : Fin M ↪ Fin N) (z : ℂ) :
    Fail f d k z (target n d k) ≤ rankError n k := by
  let r := k/8
  have hr : k ≤ 16*r := by unfold r; omega
  have hr' : 3*r ≤ k/2 := by unfold r; omega
  have hM : M ≤ N := by simpa using Fintype.card_le_of_embedding f
  obtain ⟨hR,hQ,hS⟩ := base_bounds hd hdN hN hB.1 hk hr
  rw [target, if_neg (not_lt.mpr hk)]
  refine base_bound hd (by omega) (hM.trans hN) hkM (by unfold r; omega)
    hr' hR hQ hS ?_ f z
  have h1 := (bulkRank_lower hd hk).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hr) (ridge_pos hd).le)
  push_cast at h1
  linarith only [mul_le_mul_of_nonneg_right h1 (baseError_nonneg d),
    mul_le_mul_of_nonneg_right hB.2 (Nat.cast_nonneg (α := ℝ) r)]

end Divergent

end CircularLaw
