import CircularLaw.DivPairing

/-!
# Row outputs separated by a prescribed matching
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M B N d : ℕ}

def visibleSupport (a : Fin B ↪ Fin N) (x : RowSlice N d) : Finset (Fin B) :=
  Finset.univ.filter fun j => a j ∈ x.val

theorem visible_card (a : Fin B ↪ Fin N) (x : RowSlice N d) :
    (visibleSupport a x).card ≤ d := by
  have hs : (visibleSupport a x).map a ⊆ x.val := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp hi).2
  simpa only [Finset.card_map, x.property] using Finset.card_le_card hs

theorem visible_mass (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d) (i : Fin M) :
    matrixRowL1Mass (visible a x) i = (visibleSupport a (x i)).card := by
  simp only [matrixRowL1Mass, visible, Matrix.of_apply, rowEntry, visibleSupport,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem visible_sum (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d)
    (v : EuclideanSpace ℂ (Fin B)) (i : Fin M) :
    (visible a x).toEuclideanLin v i = ∑ j ∈ visibleSupport a (x i), v j := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, visible, Matrix.of_apply,
    rowEntry, ite_mul, one_mul, zero_mul, visibleSupport, Finset.sum_filter]

def byRow (p : Equiv.Perm (Fin B)) (ω : Fin M → Bool) (i : Fin M) :=
  if ω i then p else Equiv.refl (Fin B)

theorem switched_row_difference (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d)
    (p : Equiv.Perm (Fin B)) (hp : Function.Involutive p) (ω : Fin M → Bool)
    (v : EuclideanSpace ℂ (Fin B)) (i : Fin M) :
    (visible a x).toEuclideanLin v i -
        (visible a (switchRows a (byRow p ω) x)).toEuclideanLin v i =
      if ω i then ∑ j ∈ visibleSupport a (x i), (v j - v (p j)) else 0 := by
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, visible_switch]
  by_cases hw : ω i = true
  · simp only [byRow, if_pos hw]
    rw [← Equiv.sum_comp p (fun j => visible a x i (p j) * v j)]
    unfold Function.Involutive at hp
    simp only [hp, ← Finset.sum_sub_distrib, ← mul_sub]
    simp only [visible, Matrix.of_apply, rowEntry, ite_mul, one_mul, zero_mul,
      visibleSupport, Finset.sum_filter]
  · simp [byRow, hw]

theorem single_pair_difference (a : Fin B ↪ Fin N) (x : RowSlice N d)
    (p : Equiv.Perm (Fin B)) (S U : Finset (Fin B)) (hS : ∀ i ∈ S, p i ∈ U)
    (hU : ∀ i ∈ U, p i ∈ S) (hO : ∀ i ∉ S, i ∉ U → p i = i)
    (h : uniqueRowWitness ((S ∪ U).map a) ((S ∪ U).map a) x)
    (v : EuclideanSpace ℂ (Fin B)) (w : ℂ) {u : ℝ}
    (hlarge : ∀ j ∈ S, 9*u ≤ ‖v j - w‖) (hsmall : ∀ j ∈ U, ‖v j - w‖ ≤ u) :
    8*u ≤ ‖∑ j ∈ visibleSupport a x, (v j - v (p j))‖ := by
  obtain ⟨l, hl, he⟩ := h
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
  have hm : a j ∈ x.val := by
    have hmem : a j ∈ x.val ∩ (S ∪ U).map a := by rw [he]; simp
    exact (Finset.mem_inter.mp hmem).1
  have hjv : j ∈ visibleSupport a x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  rw [Finset.sum_eq_single_of_mem j hjv]
  · rcases Finset.mem_union.mp hj with hjs | hju
    · linarith [hlarge j hjs, hsmall _ (hS j hjs), norm_sub_le_norm_sub_add_norm_sub (v j) (v (p j)) w]
    · rw [norm_sub_rev]
      linarith [hlarge _ (hU j hju), hsmall j hju, norm_sub_le_norm_sub_add_norm_sub (v (p j)) (v j) w]
  · intro i hi hij
    have hnot : i ∉ S ∪ U := by
      intro hi'
      have hmem : a i ∈ x.val ∩ (S ∪ U).map a :=
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_map.mpr ⟨i, hi', rfl⟩⟩
      rw [he, Finset.mem_singleton] at hmem
      exact hij (a.injective hmem)
    simp only [Finset.mem_union, not_or] at hnot
    rw [hO i hnot.1 hnot.2, sub_self]

end Divergent

end CircularLaw
