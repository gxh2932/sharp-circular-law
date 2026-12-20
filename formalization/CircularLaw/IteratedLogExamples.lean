import CircularLaw.ZeroColumns

/-!
# Divergence as slow as any fixed number of logarithms
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators Matrix

namespace CircularLaw

namespace Iterated

/-- Apply the natural logarithm k times, starting at n. -/
def value : ℕ → ℕ → ℝ
  | 0, n => n
  | k+1, n => Real.log (value k n)

/-- k = 0 gives the ceiling of log log n, k = 1 gives a third logarithm. -/
def degree (k n : ℕ) : ℕ := ⌈value (k+2) n⌉₊

theorem value_limit (k : ℕ) : Tendsto (value k) atTop atTop := by
  induction k with
  | zero => exact tendsto_natCast_atTop_atTop
  | succ k h => exact Real.tendsto_log_atTop.comp h

theorem degree_limit (k : ℕ) : Tendsto (degree k) atTop atTop := by
  apply tendsto_natCast_atTop_iff (R := ℝ) |>.mp
  exact tendsto_atTop_mono (fun _ => Nat.le_ceil _) (value_limit _)

theorem le_log (k : ℕ) : ∀ᶠ n : ℕ in atTop, value (k+1) n ≤ Real.log n := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ k ih =>
    filter_upwards [ih,(value_limit (k+1)).eventually_ge_atTop 0] with n h hp
    exact (Real.log_le_self hp).trans h

theorem below (k : ℕ) : Tendsto (fun n : ℕ => Real.log n - (degree k n : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro u
  filter_upwards [(value_limit 1).eventually_ge_atTop (2*(u+1)),le_log k,
    (value_limit (k+1)).eventually_gt_atTop 0,(value_limit (k+2)).eventually_ge_atTop 0] with
    n hn hl hp he
  change 2*(u+1) ≤ Real.log (n : ℝ) at hn
  have ha := log_le_half_of_pos hp
  change value (k+2) n ≤ value (k+1) n / 2 at ha
  unfold degree
  linarith [Nat.ceil_lt_add_one he]

/-- The rounded degree is smaller asymptotically than every positive
power of the preceding iterated logarithm. -/
theorem power_limit (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n => (degree k n : ℝ) / Real.rpow (value (k+1) n) β) atTop (𝓝 0) := by
  have h := value_limit (k+1)
  have hm := (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero.comp h
  have he := hm.add (((tendsto_rpow_atTop hβ).comp h).inv_tendsto_atTop)
  rw [zero_add] at he
  apply squeeze_zero' _ _ he
  · filter_upwards [h.eventually_ge_atTop 0] with n hn
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn β)
  filter_upwards [h.eventually_ge_atTop 0,(value_limit (k+2)).eventually_ge_atTop 0] with n hn he
  apply (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one he).le (Real.rpow_nonneg hn β)).trans_eq
  rw [add_div,one_div]
  rfl

end Iterated

theorem iterated_log_singular_circular_law (k : ℕ) :
    CircularConvergence (Iterated.degree k) ∧
      Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (Iterated.degree k n) =>
        (normalizedMatrix x).det ≠ 0)) atTop (𝓝 0) :=
  singular_circular_law _ (Iterated.degree_limit k) (Iterated.below k)

end CircularLaw
