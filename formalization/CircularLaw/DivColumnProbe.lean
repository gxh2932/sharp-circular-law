import CircularLaw.DivExposure

/-!
# The small-ball bound for a new column given enough residual probability mass
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

open scoped Matrix

variable {n N s d k : ℕ} {z : ℂ}

theorem exposed_bound (hd : d ≤ N) (J : Finset (Fin N)) (E : (Fin s → RowSlice N d) → Prop)
    {p : ℝ} (h : ∀ x : Fin s → RowSlice N d,
      uniformProbability (fun y : ∀ i, RowSliceExposureFiber J (x i) =>
        E (fun i => (y i).val)) ≤ p) : uniformProbability E ≤ p := by
  letI := rowSlice_nonempty hd
  apply le_trans (uniformProbability_le_fiber_reference (observed J) E (fun _ => p)
    (fun _ _ _ => rfl) ?_) (finiteMean_const p).le
  intro x
  exact (uniformProbability_product_fiber_eq (fun _ : Fin s => @rowSliceExposedSupport N d J)
    x E).le.trans (h x)

theorem observed_fiber (J : Finset (Fin N)) (x : Fin s → RowSlice N d)
    (y : ∀ i, RowSliceExposureFiber J (x i)) : observed J (fun i => (y i).val) = observed J x :=
  funext fun i => (y i).property

def focus (A : Matrix (Fin s) (Fin s) ℂ) (n k : ℕ) :=
  heavySet (tailSpace Aᴴ (Nat.sub_le s (reserve k))) (weightLevel n k)

def mass (f : Fin s ↪ Fin N) (z : ℂ) (x : Fin s → RowSlice N d) (n k : ℕ) :=
  ∑ i ∈ focus (sample f z x) n k, rate (seen f) (x i)

theorem observed_mass (f : Fin s ↪ Fin N) (z : ℂ) {x y : Fin s → RowSlice N d}
    (h : observed (seen f) x = observed (seen f) y) :
    mass f z x n k = mass f z y n k := by
  simp only [mass,observed_sample f z h,observed_rate h]

theorem Stage.rate_bound (h : Stage n N s d k z) (f : Fin s ↪ Fin N) (x : RowSlice N d) :
    rate (seen f) x ≤ 1/2 := by
  apply rate_small
  rw [seen_card]
  have := h.hidden
  have := h.sparse
  have := h.reserve_lower
  omega

theorem Stage.column_probe (h : Stage n N s d k z) (f : Fin s ↪ Fin N)
    (j : Fin N) (hj : j ∉ seen f) :
    uniformProbability (fun x : Fin s → RowSlice N d =>
      massGoal ≤ mass f z x n k ∧
        probeFailure (sample f z x)ᴴ (reserve k) (gate n k) (newColumn j x)) ≤ tiny := by
  apply exposed_bound (by have := h.degree_visible; omega) (seen f)
  intro x
  letI : ∀ i, Nonempty (RowSliceExposureFiber (seen f) (x i)) := fun i => ⟨⟨x i,rfl⟩⟩
  by_cases hm : massGoal ≤ mass f z x n k
  · let Y := fun y : ∀ i, RowSliceExposureFiber (seen f) (x i) => newColumn j (fun i => (y i).val)
    let E := fun i (y : RowSliceExposureFiber (seen f) (x i)) => j ∈ y.val.val
    let V := tailSpace (sample f z x)ᴴ (Nat.sub_le s (reserve k))
    refine (uniformProbability_mono ?_).trans (product_projection V Y E
      (fun _ _ => by simp [Y,newColumn,E,rowEntry]) (fun i => rate (seen f) (x i)) (fun i => rate_eq _ _ _ hj)
      (fun i => h.rate_bound f _) (weight_pos _ _) h.toScale.gate_weight hm)
    intro y hy
    have he := hy.2.2
    rw [observed_sample f z (observed_fiber _ x y)] at he
    exact he
  apply prob_empty tiny_pos.le
  intro y hy
  exact hm (hy.1.trans_eq (observed_mass f z (observed_fiber _ x y)))

end Divergent

end CircularLaw
