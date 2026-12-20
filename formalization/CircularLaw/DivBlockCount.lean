import CircularLaw.DivColumnProbe
import CircularLaw.SliceResampling

/-!
# Uniform expectation of row counts and the cost of detecting a rare block
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {N d s : ℕ}

theorem prob_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] (i : ι) (E : α i → Prop) :
    uniformProbability (fun x : ∀ i, α i => E (x i)) = uniformProbability E := by
  letI : ∀ i, MeasurableSpace (α i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (α i) := fun _ => ⟨fun _ => trivial⟩
  have he := (measurePreserving_eval (fun i => finiteUniformMeasure (α i)) i).map_eq
  rw [← finiteUniformMeasure_real,← finiteUniformMeasure_real E,finiteUniformMeasure_pi,
    ← he,map_measureReal_apply (measurable_pi_apply i) (Set.to_countable _).measurableSet]
  rfl

def drawSet {α : Type*} (b : α → Prop) (x : Fin s → α) :=
  Finset.univ.filter (fun i => b (x i))

def touch (J : Finset (Fin N)) (x : RowSlice N d) := ∃ j ∈ J, j ∈ x.val

theorem mem_draw {α : Type*} (b : α → Prop) (x : Fin s → α) (i : Fin s) :
    i ∈ drawSet b x ↔ b (x i) := by simp [drawSet]

theorem mean_count {Ω ι : Type*} [Fintype Ω] (T : Finset ι) (G : Ω → Finset ι)
    [DecidableEq ι] :
    finiteMean (fun x => ((T ∩ G x).card:ℝ)) =
      ∑ i ∈ T, uniformProbability (fun x => i ∈ G x) := by
  have he (x : Ω) : T ∩ G x = T.filter (fun i => i ∈ G x) := by ext; simp
  simp only [he, Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [finiteMean_finset_sum T (fun i x => if i ∈ G x then (1:ℝ) else 0)]
  simp only [finiteMean_indicator]

theorem mean_draw {α : Type*} [Fintype α] [Nonempty α] (b : α → Prop) :
    finiteMean (fun x : Fin s → α => ((drawSet b x).card:ℝ)) =
      (s:ℝ) * uniformProbability b := by
  have he := mean_count (Finset.univ : Finset (Fin s)) (drawSet b)
  simpa only [Finset.univ_inter,mem_draw,prob_eval (α := fun _ => α),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using he

theorem rare_block_cost (J D : Finset (Fin N)) (hD : Disjoint D J)
    (x : Fin s → RowSlice N d) (T : Finset (Fin s)) :
    finiteMean (fun y : ∀ i, RowSliceExposureFiber J (x i) =>
      ((T ∩ drawSet (touch D) (fun i => (y i).val)).card : ℝ)) ≤
        (D.card:ℝ) * ∑ i ∈ T, rate J (x i) := by
  letI : ∀ i, Nonempty (RowSliceExposureFiber J (x i)) := fun i => ⟨⟨x i,rfl⟩⟩
  rw [mean_count T (fun y : ∀ i, RowSliceExposureFiber J (x i) =>
    drawSet (touch D) (fun i => (y i).val)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [mem_draw]
  rw [prob_eval (α := fun i => RowSliceExposureFiber J (x i)) i (fun y => touch D y.val)]
  have hu := uniformProbability_finset_exists_le D
    (fun j (y : RowSliceExposureFiber J (x i)) => j ∈ y.val.val)
  have he : (∑ j ∈ D, uniformProbability (fun y : RowSliceExposureFiber J (x i) =>
      j ∈ y.val.val)) = (D.card:ℝ) * rate J (x i) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => rate_eq J (x i) j (Finset.disjoint_left.mp hD hj)
  exact hu.trans_eq he

end Divergent

end CircularLaw
