import CircularLaw.LossMoment

/-!
# The regularization parameter must vanish
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace LogLoss

open Divergent Dense

def costFloor (K r : ℝ) := Real.log (1 + r^2 / (2*K)^2)

variable {K r s η : ℝ}

theorem floor_pos (hk : 0 < K) (hr : 0 < r) : 0 < costFloor K r :=
  Real.log_pos (lt_add_of_pos_right _ (by positivity))

theorem scalar_floor (hk : 0 < K) (hr : 0 < r) (hs : 0 < s) (hη : r ≤ |η|) :
    costFloor K r * (1 - (2*K)⁻¹*s) ≤ Real.log (1 + η^2/s^2) := by
  have h0 := floor_pos hk hr
  rcases le_total s (2*K) with h|h
  · refine (mul_le_of_le_one_right h0.le (sub_le_self 1 (by positivity))).trans ?_
    unfold costFloor
    apply Real.log_le_log (by positivity)
    have ht : r^2 ≤ η^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hr.le hη 2
    exact add_le_add le_rfl ((div_le_div_of_nonneg_right ht (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hs.le h 2)))
  · have hh : 1 ≤ (2*K)⁻¹*s := (le_inv_mul_iff₀ (by positivity)).mpr (by simpa)
    exact (mul_nonpos_of_nonneg_of_nonpos h0.le (sub_nonpos.mpr hh)).trans
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

theorem lower_bound {n : ℕ} {A : Square n} (hn : 0 < n) (ha : A.det ≠ 0)
    (hk : 0 < K) (hr : 0 < r) (hη : r ≤ |η|)
    (h : finiteMean (orderedSquareSingularValues A) ≤ K) :
    costFloor K r / 4 ≤ regularizationLoss A η := by
  letI : NeZero n := ⟨hn.ne'⟩
  have ht := finiteMean_mono (fun i =>
    scalar_floor hk hr (square_singular_values_pos_of_det_ne_zero A ha i) hη)
  rw [finiteMean_const_mul,finiteMean_sub,finiteMean_const,finiteMean_const_mul] at ht
  have hb : (2*K)⁻¹ * finiteMean (orderedSquareSingularValues A) ≤ 1/2 :=
    (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
  have hl := (mul_le_mul_of_nonneg_left
    (show 1/2 ≤ 1 - (2*K)⁻¹ * finiteMean (orderedSquareSingularValues A) by linarith)
    (floor_pos hk hr).le).trans ht
  unfold regularizationLoss
  rw [finiteMean,Fintype.card_fin] at hl
  rw [mul_comm 2,← div_div]
  linarith

theorem necessary {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {X : ∀ n, Ω n → Square n}
    {η : ℕ → ℝ} (hk : 0 < K) (hn : ∀ᶠ n in atTop, Nonempty (Ω n))
    (h : ∀ᶠ n in atTop, ∀ x, finiteMean (orderedSquareSingularValues (X n x)) ≤ K)
    (hl : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => uniformProbability (fun x =>
      (X n x).det = 0 ∨ ε < regularizationLoss (X n x) (η n))) atTop (𝓝 0)) :
    Tendsto η atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  have h0 := floor_pos hk hr
  have ht := hl (costFloor K r / 8) (by positivity)
  filter_upwards [eventually_gt_atTop 0,hn,h,ht.eventually (gt_mem_nhds zero_lt_one)]
    with n h1 h2 h3 h4
  rw [Real.dist_eq,sub_zero]
  by_contra! hge
  letI := h2
  apply h4.not_ge
  rw [← uniformProbability_true (α := Ω n)]
  apply uniformProbability_mono
  intro x _
  by_cases hx : (X n x).det = 0
  · exact Or.inl hx
  exact Or.inr (lt_of_lt_of_le (by linarith) (lower_bound h1 hx hk hr hge (h3 x)))

end LogLoss

end CircularLaw
