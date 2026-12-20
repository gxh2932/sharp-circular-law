import CircularLaw.DivSparseResponse

/-!
# When a shifted near-kernel vector fits a prescribed exceptional set
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ]

def Spike (C : Set ℂ) (S T : Finset ι) (u δ : ℝ) (v : EuclideanSpace ℂ ι) : Prop :=
  ∃ w ∈ C, (∀ j ∈ S, 9*u ≤ ‖v j - w‖) ∧ (∀ j ∉ T, ‖v j - w‖ ≤ δ)

def Compressed (A : Matrix ρ ι ℂ) (e : ρ ↪ ι) (z : ℂ)
    (C : Set ℂ) (S T : Finset ι) (u δ r : ℝ) : Prop :=
  ∃ v, Spike C S T u δ v ∧ ‖(diagonalEmbeddedShift A e z).toEuclideanLin v‖ ^ 2 ≤ r * u ^ 2

def Testable (P : Matrix ρ ι ℂ) (Q : (ρ → Bool) → Matrix ρ ι ℂ)
    (I : Finset ρ) (z : ℂ) (C : Set ℂ) (S T : Finset ι) (u δ : ℝ) : Prop :=
  ∀ i ∈ I, (matrixRowL1Mass P i + ‖z‖) * δ ≤ u ∧
    ∀ ω v, Spike C S T u δ v →
      if ω i then 8*u ≤ ‖P.toEuclideanLin v i - (Q ω).toEuclideanLin v i‖
      else P.toEuclideanLin v i = (Q ω).toEuclideanLin v i

def predictionCost (n t m r L : ℝ) :=
  5 * Real.exp (-L) * n + L * (2 + 2*t + r) - (m-r) * Real.log 2

theorem compressed_probability [DecidableEq ρ] (P : Matrix ρ ι ℂ)
    (Q : (ρ → Bool) → Matrix ρ ι ℂ) (e : ρ ↪ ι) (z : ℂ) (I : Finset ρ)
    (C : Set ℂ) (S T : Finset ι) {u δ m r L n : ℝ}
    (hu : 0 < u) (hδ : 0 ≤ δ) (hI : m ≤ I.card) (hn : (I.card : ℝ) ≤ n)
    (hL : 0 ≤ L) (ht : Testable P Q I z C S T u δ) :
    uniformProbability (fun ω : ρ → Bool => Compressed (Q ω) e z C S T u δ r) ≤
      Real.exp (predictionCost n T.card m r L) := by
  let A := diagonalEmbeddedShift P e z
  refine (residual_prediction _ I (response A T) (r := r) hu hI hL ?_).trans ?_
  · rintro ω ⟨v, hv, hy⟩
    have hvCopy := hv
    obtain ⟨w, _, _, hw⟩ := hvCopy
    let b : Params T := (w, fun j => v j)
    let y := (diagonalEmbeddedShift (Q ω) e z).toEuclideanLin v
    let err := fun i => A.toEuclideanLin v i - response A T i b
    refine ⟨b, fun i => y i - err i, y, hy, ?_⟩
    intro i hi
    obtain ⟨hm, htest⟩ := ht i hi
    constructor
    · rw [sub_sub_cancel]
      exact (param_bound A T i v w hδ hw).trans
        ((mul_le_mul_of_nonneg_right (shifted_mass P e z i) hδ).trans hm)
    · have heq : response A T i b - (y i - err i) =
          P.toEuclideanLin v i - (Q ω).toEuclideanLin v i := by
        dsimp only [err, A, y]
        rw [shifted_entry, shifted_entry]
        abel
      specialize htest ω v hv
      split <;> rename_i hω
      · rw [heq]
        simpa only [if_pos hω] using htest
      · apply sub_eq_zero.mp
        rw [heq]
        exact sub_eq_zero.mpr (by simpa only [if_neg hω] using htest)
  · apply Real.exp_le_exp.mpr
    rw [params_rank]
    push_cast
    unfold predictionCost
    nlinarith [mul_le_mul_of_nonneg_left hn (Real.exp_pos (-L)).le]

theorem switched_compressed_probability {α : Type*} [Fintype α] [Nonempty α] [DecidableEq ρ]
    (A : α → Matrix ρ ι ℂ) (σ : (ρ → Bool) → Equiv.Perm α)
    (e : ρ ↪ ι) (z : ℂ) (C : Set ℂ) (S T : Finset ι) (B : α → Prop)
    {u δ m r L n : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hn : (Fintype.card ρ : ℝ) ≤ n)
    (hL : 0 ≤ L)
    (ht : ∀ x, ¬B x → ∃ I : Finset ρ, m ≤ I.card ∧
      Testable (A x) (fun ω => A (σ ω x)) I z C S T u δ) :
    uniformProbability (fun x => Compressed (A x) e z C S T u δ r) ≤
      uniformProbability B + Real.exp (predictionCost n T.card m r L) := by
  apply switching_bound σ _ B (Real.exp_pos _).le
  intro x hx
  obtain ⟨I, hI, ht'⟩ := ht x hx
  exact compressed_probability (A x) (fun ω => A (σ ω x)) e z I C S T hu hδ
    hI ((Nat.cast_le.mpr (Finset.card_le_univ I)).trans hn) hL ht'

end Divergent

end CircularLaw
