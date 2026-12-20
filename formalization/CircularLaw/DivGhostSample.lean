import CircularLaw.DivBlockReady
import CircularLaw.IndependentLowerTail
import CircularLaw.DivSwitching

/-!
# Counting a large coordinate set in a second independent sample
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {s N k d : ℕ} {α : Type*} [Fintype α] [Nonempty α]

structure DrawReady (b : α → Prop) (N k : ℕ) : Prop where
  rank : 0 < k
  lower : intensity * k / 2 ≤ uniformProbability b * N
  upper : uniformProbability b * N ≤ 2 * intensity * k

theorem BlockReady.draw (h : BlockReady N d k) (D : Finset (Fin N))
    (hD : D.card = blockSize k d) : DrawReady (touch (d := d) D) N k :=
  ⟨h.rank,(h.touch_law D hD).1,(h.touch_law D hD).2⟩

namespace DrawReady
variable {b : α → Prop}

omit [Nonempty α] in
theorem ghost_mean (h : DrawReady b N k) (T : Finset (Fin s))
    (hT : beta * N/2 ≤ T.card) :
    2*testSize k ≤ ∑ i, uniformProbability (fun x => i ∈ T ∧ b x) := by
  have hh : (∑ i, uniformProbability (fun x => i ∈ T ∧ b x)) =
      (T.card:ℝ)*uniformProbability b := by
    have he (i) : uniformProbability (fun x => i ∈ T ∧ b x) =
        if i ∈ T then uniformProbability b else 0 := by
      by_cases hi : i ∈ T
      · simp [hi]
      simp [hi,uniformProbability]
    simp only [he, ← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul]
  rw [hh]
  have hx := mul_le_mul_of_nonneg_right hT (uniformProbability_nonneg b)
  have hy := mul_le_mul_of_nonneg_right h.lower beta_pos.le
  unfold testSize
  linarith only [hx,hy,congrArg (fun a : ℝ => a*(k:ℝ)) intensity_exact, Nat.cast_nonneg (α := ℝ) k]

theorem ghost_count (h : DrawReady b N k) (T : Finset (Fin s))
    (hT : beta * N/2 ≤ T.card) :
    1/2 ≤ uniformProbability (fun y : Fin s → α =>
      testSize k ≤ ((T ∩ drawSet b y).card:ℝ)) := by
  let E := fun i x => i ∈ T ∧ b x
  have he (y : Fin s → α) : (T ∩ drawSet b y).card = coordinateEventCount E y := by
    unfold coordinateEventCount
    congr 1
    ext i
    simp [E,mem_draw]
  have ha : 2*testSize k ≤ ∑ i, uniformProbability (E i) := h.ghost_mean T hT
  rw [← sub_sub_cancel 1 (uniformProbability _),← uniformProbability_not]
  suffices uniformProbability (fun y : Fin s → α => ¬testSize k ≤ ((T ∩ drawSet b y).card:ℝ))
      ≤ 1/2 by linarith
  refine (uniformProbability_mono ?_).trans ((independent_lower_tail_half E).trans ?_)
  · intro y hy
    rw [he] at hy
    exact (lt_of_not_ge hy).trans_le (by linarith only [ha])
  · have hk : (1:ℝ) ≤ k := by exact_mod_cast h.rank
    unfold testSize at ha
    have hb : 1 ≤ binomialHalfRate * ∑ i, uniformProbability (E i) := by
      have hr : 1/10 ≤ binomialHalfRate := by unfold binomialHalfRate; linarith [Real.log_two_lt_d9]
      nlinarith only [mul_le_mul_of_nonneg_right hr
        (show 0 ≤ ∑ i, uniformProbability (E i) by linarith), ha, hk]
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    linarith [Real.add_one_le_exp (binomialHalfRate * ∑ i, uniformProbability (E i))]

theorem pair_size (h : DrawReady b N k) (hs : s ≤ N) :
    uniformProbability (fun x : (Fin s → α) × (Fin s → α) =>
      unionCap k < ((drawSet b x.1 ∪ drawSet b x.2).card:ℝ)) ≤ tiny := by
  have hk := h.rank
  have hi := intensity_pos
  have hc : 0 < unionCap k := by unfold unionCap; positivity
  let f := fun x : Fin s → α => ((drawSet b x).card:ℝ)
  apply prob_moment (g := fun x => f x.1 + f x.2) hc (fun _ => by unfold f; positivity)
  · intro x hx
    exact le_trans hx.le (by unfold f; exact_mod_cast Finset.card_union_le _ _)
  rw [finiteMean_prod_fubini]
  simp only [finiteMean_add,finiteMean_const,f,mean_draw]
  have he := mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ N by exact_mod_cast hs)
    (uniformProbability_nonneg b)
  unfold unionCap tiny
  linarith only [he,h.upper,show 0 ≤ intensity*k by positivity]

end DrawReady

end Divergent

end CircularLaw
