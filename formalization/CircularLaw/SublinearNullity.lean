import CircularLaw.ZeroColumns

/-!
# Corollary 1.4. Arbitrarily large sublinear nullity

For any positive sublinear target k, half the logarithm of n/k (rounded down)
makes the expected count of zero columns large compared to k. The row-sum
matrix itself has at least that many independent kernel directions whenever
the count reaches the target.
-/

noncomputable section
open Classical Filter
open scoped Topology BigOperators Matrix

namespace CircularLaw
open Divergent

/-- Restriction to the coordinates outside the zero columns suffices to compute Mv. -/
theorem zero_columns_le_nullity {n d : ℕ} (x : RowSliceMatrix n d) :
    (flat 0 x).card ≤ Module.finrank ℂ (LinearMap.ker (sliceMatrix x).toLin') := by
  let T := flat 0 x
  let L : (Fin n → ℂ) →ₗ[ℂ] ((Tᶜ : Finset (Fin n)) → ℂ) :=
    LinearMap.pi fun i : (Tᶜ : Finset (Fin n)) => LinearMap.proj i.val
  have hk : LinearMap.ker L ≤ LinearMap.ker (sliceMatrix x).toLin' := by
    intro v hv
    have he := LinearMap.mem_ker.mp hv
    apply LinearMap.mem_ker.mpr
    ext i
    change ∑ j, rowEntry (x i) j * v j = 0
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j ∈ T
    · exact mul_eq_zero_of_left ((Finset.mem_filter.mp hj).2 i) _
    · have hz : v j = 0 := congrFun he
        (⟨j,Finset.mem_compl.mpr hj⟩ : (Tᶜ : Finset (Fin n)))
      rw [hz,mul_zero]
  have he := Submodule.finrank_mono hk
  have hdim := L.finrank_range_add_finrank_ker
  have hl := (LinearMap.range L).finrank_le
  simp at hl
  simp only [Module.finrank_pi, Fintype.card_fin] at hdim
  have ht : T.card ≤ n := by simpa using Finset.card_le_univ T
  change T.card ≤ _
  omega

/-- The witness for Corollary 1.4. Only the eventual degrees enter the limit. -/
def nullityDegree (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  ⌊Real.log ((n : ℝ) / k n) / 2⌋₊

namespace Nullity

variable {k : ℕ → ℕ}

/-- The unrounded half-logarithm tends to infinity without monotonicity. -/
theorem scale (hk : ∀ᶠ n in atTop, 0 < k n)
    (hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) / k n) / 2) atTop atTop := by
  have hpos : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hs, ?_⟩
    filter_upwards [hk,eventually_gt_atTop 0] with n hp hn
    change (0 : ℝ) < (k n : ℝ) / n
    positivity
  have hi : Tendsto (fun n : ℕ => (n : ℝ) / k n) atTop atTop := by
    simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hpos
  exact (Real.tendsto_log_atTop.comp hi).atTop_div_const (by norm_num)

/-- In log units the margin over the target still diverges after rounding down. -/
theorem margin (hk : ∀ᶠ n in atTop, 0 < k n)
    (hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log n - (nullityDegree k n : ℝ) - Real.log (k n))
      atTop atTop := by
  have h := scale hk hs
  apply tendsto_atTop_mono' atTop _ h
  filter_upwards [hk,eventually_gt_atTop 0,h.eventually_ge_atTop 0] with n hp hn h0
  have hf : (nullityDegree k n : ℝ) ≤ Real.log ((n : ℝ) / k n) / 2 := Nat.floor_le h0
  rw [Real.log_div (by positivity) (by positivity)] at hf ⊢
  linarith

theorem below_log (hk : ∀ᶠ n in atTop, 0 < k n)
    (hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log n - (nullityDegree k n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (margin hk hs)
  filter_upwards [hk] with n hp
  exact sub_le_self _ (Real.log_nonneg (by exact_mod_cast hp : (1 : ℝ) ≤ k n))

/-- A factor of two suffices for relative concentration to imply the target. -/
theorem mean_bound (hk : ∀ᶠ n in atTop, 0 < k n)
    (hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 2 * (k n : ℝ) ≤ Void.expected n (nullityDegree k n) := by
  have hl := below_log hk hs
  filter_upwards [hk,Void.log_range hl,(margin hk hs).eventually_ge_atTop (Real.log 2 + 1),
    (Void.error_zero hl).eventually (gt_mem_nhds zero_lt_one)] with n hp hn hm he
  refine le_trans ?_ (Void.lower hn.1 hn.2.2)
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity)]
  linarith

end Nullity

/-- The same degree sequence gives the circular limit and the prescribed lower
bound on the complex nullity of the unnormalized matrix with high probability. -/
theorem sublinear_nullity (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 0 < k n)
    (hs : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 0)) :
    ∃ d : ℕ → ℕ, (∀ᶠ n in atTop, 0 < d n ∧ d n < n) ∧ Tendsto d atTop atTop ∧
      Tendsto (fun n => (d n : ℝ) / n) atTop (𝓝 0) ∧ CircularConvergence d ∧
      Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
        k n ≤ Module.finrank ℂ (LinearMap.ker (sliceMatrix x).toLin'))) atTop (𝓝 1) := by
  let d := nullityDegree k
  have hd : Tendsto d atTop atTop := tendsto_nat_floor_atTop.comp (Nullity.scale hk hs)
  have hl := Nullity.below_log hk hs
  have hv : ∀ᶠ n in atTop, 0 < d n ∧ d n < n := by
    filter_upwards [hd.eventually_gt_atTop 0,Void.log_range hl] with n hp hn
    have : 2 * d n ≤ n := hn.2.2
    omega
  refine ⟨d,hv,hd,?_,(singular_circular_law d hd hl).1,?_⟩
  · have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
      simpa only [Real.rpow_one, Function.comp_apply] using
        (isLittleO_log_rpow_rpow_atTop 1 (s := 1) zero_lt_one).tendsto_div_nhds_zero.comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hlog
    filter_upwards [Void.log_range hl] with n hn
    exact div_le_div_of_nonneg_right hn.2.1 (by positivity)
  · have hfail : Tendsto (fun n => uniformProbability (fun x : RowSliceMatrix n (d n) =>
        ¬ k n ≤ Module.finrank ℂ (LinearMap.ker (sliceMatrix x).toLin'))) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => uniformProbability_nonneg _) ?_
        (zero_column_concentration d hl (1/2) (by norm_num))
      filter_upwards [Nullity.mean_bound hk hs] with n hμ
      apply uniformProbability_mono
      intro x hx
      have ht : ((flat 0 x).card : ℝ) < k n := by
        exact_mod_cast lt_of_le_of_lt (zero_columns_le_nullity x) (lt_of_not_ge hx)
      change 2 * (k n : ℝ) ≤ Void.expected n (d n) at hμ
      exact le_trans (by linarith) (neg_le_abs _)
    have h := hfail.const_sub 1
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hv] with n hn
    letI := rowSlice_nonempty hn.2.le
    rw [uniformProbability_not,sub_sub_cancel]

end CircularLaw
