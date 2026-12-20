import CircularLaw.DivColumnCompression

/-!
# Absorbing both support counts into the probability of the switch tests
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

def Fits {ι ρ : Type*} [Fintype ι] [Fintype ρ] (P : Matrix ρ ι ℂ)
    (e : ρ ↪ ι) (z : ℂ) (C : Set ℂ) (s t : ℕ) (u δ : ℝ) : Prop :=
  ∃ S T : Finset ι, S.card = s ∧ T.card = t ∧ S ⊆ T ∧ Compressed P e z C S T u δ t

def cost (N t : ℕ) (L : ℝ) := Real.exp (-L) * N + L * t

structure CompressionBudget (N d s t : ℕ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  sizes : s ≤ t
  small : (t : ℝ) ≤ (d : ℝ) * s / 16
  room : 7 * Real.exp (-L) * N + L * (2 + 5*(t : ℝ)) ≤ (d : ℝ) * s / 64

theorem CompressionBudget.absorbed {N d s t : ℕ} {L : ℝ}
    (h : CompressionBudget N d s t L) {w m : ℝ}
    (hw : w ≤ -((d : ℝ) * s) / 16) (hm : (d : ℝ) * s / 4 ≤ m) :
    Real.exp w + Real.exp (predictionCost N t m t L) ≤
      2 * Real.exp (-((d : ℝ) * s) / 32 - 2 * cost N t L) := by
  have h₁ : 0 ≤ Real.exp (-L) * (N : ℝ) := by positivity
  have h₂ := mul_nonneg h.nonneg (Nat.cast_nonneg (α := ℝ) t)
  have h₃ : 0 ≤ (d : ℝ) * s := by positivity
  have h₄ : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by linarith [h.small] : 0 ≤ m - t)
  rw [two_mul]
  apply add_le_add <;> apply Real.exp_le_exp.mpr
  · unfold cost
    linarith [h.room, h.nonneg]
  · unfold predictionCost cost
    linarith [h.room, h.small]

theorem fits_union {α ι ρ : Type*} [Fintype α] [Fintype ι] [Fintype ρ]
    (P : α → Matrix ρ ι ℂ) (e : ρ ↪ ι) (z : ℂ) (C : Set ℂ)
    {N d s t : ℕ} {L u δ : ℝ} (hn : Fintype.card ι ≤ N)
    (h : CompressionBudget N d s t L)
    (hf : ∀ S T : Finset ι, S.card = s → T.card = t → S ⊆ T →
      uniformProbability (fun x => Compressed (P x) e z C S T u δ t) ≤
        2 * Real.exp (-((d : ℝ) * s) / 32 - 2 * cost N t L)) :
    uniformProbability (fun x => Fits (P x) e z C s t u δ) ≤
      2 * Real.exp (-((d : ℝ) * s) / 32) := by
  let A := exceptions (Finset.univ : Finset ι) t
  have hA : (A.card : ℝ) ≤ Real.exp (cost N t L) := by
    apply (exceptions_bound _ _ h.nonneg).trans
    rw [Finset.card_univ]
    exact Real.exp_le_exp.mpr (add_le_add
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Real.exp_pos _).le) le_rfl)
  let F := (A ×ˢ A).filter (fun p => p.1.card = s ∧ p.2.card = t ∧ p.1 ⊆ p.2)
  have hF : (F.card : ℝ) ≤ Real.exp (2 * cost N t L) := by
    apply (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans
    rw [Finset.card_product, Nat.cast_mul, two_mul, Real.exp_add]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) hA
  let G := fun p : Finset ι × Finset ι => fun x : α => Compressed (P x) e z C p.1 p.2 u δ t
  have hfix (p) (hp : p ∈ F) : uniformProbability (G p) ≤
      2 * Real.exp (-((d : ℝ) * s) / 32 - 2 * cost N t L) := by
    obtain ⟨hs, ht, hsub⟩ := (Finset.mem_filter.mp hp).2
    exact hf p.1 p.2 hs ht hsub
  refine (small_union _ F G ?_ hfix).trans ?_
  · rintro x ⟨S,T,hs,ht,hsub,hx⟩
    have hS : S ∈ A := mem_exceptions.mpr ⟨Finset.subset_univ _, Nat.cast_le.mpr (hs.le.trans h.sizes)⟩
    have hT : T ∈ A := mem_exceptions.mpr ⟨Finset.subset_univ _, Nat.cast_le.mpr ht.le⟩
    exact ⟨(S,T), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS,hT⟩, hs,ht,hsub⟩, hx⟩
  · apply (mul_le_mul_of_nonneg_right hF (by positivity)).trans_eq
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel]

end Divergent

end CircularLaw
