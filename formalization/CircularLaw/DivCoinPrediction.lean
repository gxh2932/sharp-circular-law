import CircularLaw.DivPatternEntropy

/-!
# Recovering independent coin flips from a small set of predictions
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prescribed_coins (I : Finset ι) (b : ι → Bool) :
    uniformProbability (fun ω : ι → Bool => ∀ i ∈ I, ω i = b i) =
      Real.exp (-(I.card : ℝ) * Real.log 2) := by
  let E := fun (i : ι) (c : Bool) => i ∈ I → c = b i
  have h (i : ι) : uniformProbability (E i) = if i ∈ I then (1/2 : ℝ) else 1 := by
    by_cases hi : i ∈ I
    · have hi' : E i = fun c => c = b i := by funext c; simp [E, hi]
      rw [hi', if_pos hi]
      simp [uniformProbability, Nat.card_eq_fintype_card]
    · simp [E, hi, uniformProbability_true]
  change uniformProbability (fun ω : ι → Bool => ∀ i, E i (ω i)) = _
  rw [uniformProbability_pi E]
  simp_rw [h]
  rw [Fintype.prod_ite_mem, Finset.prod_const, neg_mul, Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div, inv_pow]

/-- The set of prescribed coordinates may itself depend on the prediction. -/
theorem prediction_bound {α : Type*} (F : Finset α) (S : Finset ι)
    (U : α → Finset ι) (b : α → ι → Bool) {A L m r : ℝ}
    (hF : (F.card : ℝ) ≤ Real.exp A) (hL : 0 ≤ L) :
    uniformProbability (fun ω : ι → Bool => ∃ a ∈ F,
      U a ⊆ S ∧ m ≤ (U a).card ∧
      (((U a).filter (fun i => ω i ≠ b a i)).card : ℝ) ≤ r) ≤
      Real.exp (A + (Real.exp (-L) * S.card + L * r) - (m-r) * Real.log 2) := by
  let G := exceptions S r
  let H := F ×ˢ G
  let E := fun p : α × Finset ι => fun ω : ι → Bool =>
    m - r ≤ ((U p.1 \ p.2).card : ℝ) ∧ ∀ i ∈ U p.1 \ p.2, ω i = b p.1 i
  have hp (p : α × Finset ι) : uniformProbability (E p) ≤
      Real.exp (-((m-r) * Real.log 2)) := by
    by_cases h : m - r ≤ ((U p.1 \ p.2).card : ℝ)
    · apply (uniformProbability_mono (E := E p)
        (F := fun ω => ∀ i ∈ U p.1 \ p.2, ω i = b p.1 i) (fun _ he => he.2)).trans
      rw [prescribed_coins]
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num)))
    · have hfalse : E p = fun _ => False := by funext w; simp only [E, h, false_and]
      rw [hfalse]
      simp [uniformProbability]
      positivity
  refine (uniformProbability_mono ?_).trans ((uniformProbability_finset_exists_le H E).trans ?_)
  · rintro ω ⟨a, ha, hUS, hm, hr⟩
    let T := (U a).filter (fun i => ω i ≠ b a i)
    have hT : T ⊆ U a := Finset.filter_subset _ _
    have hG : T ∈ G := mem_exceptions.mpr ⟨hT.trans hUS, hr⟩
    refine ⟨(a,T), Finset.mem_product.mpr ⟨ha,hG⟩, ?_, ?_⟩
    · change m-r ≤ ((U a \ T).card : ℝ)
      rw [Finset.card_sdiff_of_subset hT, Nat.cast_sub (Finset.card_le_card hT)]
      exact sub_le_sub hm hr
    · intro i hi
      obtain ⟨hiU, hiT⟩ := Finset.mem_sdiff.mp hi
      by_contra he
      exact hiT (Finset.mem_filter.mpr ⟨hiU,he⟩)
  · apply (Finset.sum_le_sum (s := H) (fun p _ => hp p)).trans
    rw [Finset.sum_const, nsmul_eq_mul, sub_eq_add_neg _ ((m - r) * Real.log 2), Real.exp_add, Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    simp only [H, Finset.card_product, Nat.cast_mul]
    exact mul_le_mul hF (exceptions_bound S r hL) (by positivity) (Real.exp_pos _).le

end Divergent

end CircularLaw
