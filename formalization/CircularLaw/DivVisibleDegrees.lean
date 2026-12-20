import CircularLaw.DivFitBounds
import CircularLaw.ColumnDegreeRestriction

/-!
# How many visible rows can lose half their weight?
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {M N B d : ℕ}

def shortRows (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d) :=
  Finset.univ.filter fun i => 2 * (visibleSupport a (x i)).card < d

theorem support_split (a : Fin B ↪ Fin N) (r : RowSlice N d) :
    (visibleSupport a r).card + (r.val ∩ (Finset.univ.map a)ᶜ).card = d := by
  have he : (visibleSupport a r).map a = r.val ∩ Finset.univ.map a := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_map, visibleSupport, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hl,l,rfl⟩
    · rintro ⟨hl,l,rfl⟩
      exact ⟨l,hl,rfl⟩
  have hc := congrArg Finset.card he
  rw [Finset.card_map] at hc
  rw [hc, ← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff, r.property]

theorem short_rows_bound (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d)
    (hN : 0 < N) (hd : 512 ≤ d) (hB : 512 * (N-B) ≤ N)
    (hCol : MatrixColumnDegreeBudget (visible (Function.Embedding.refl _) x) 8 N d) :
    8 * (shortRows a x).card ≤ N := by
  let H := (Finset.univ.map a)ᶜ
  have hH : H.card = N-B := by
    simp only [H, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum : ((shortRows a x).card : ℝ) * ((d : ℝ) / 2) ≤
      rowSliceEdgeCount Finset.univ H x := by
    rw [rowSliceEdgeCount_eq_intersection_sum, Nat.cast_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (((x i).val ∩ H).card : ℝ))
      (Finset.subset_univ (shortRows a x)) (by intros; positivity))
    apply Finset.sum_le_sum
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    have h' : d ≤ 2 * ((x i).val ∩ H).card := by
      dsimp only [H]
      have := support_split a (x i)
      omega
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
    exact_mod_cast h'
  have hh := hCol H
  rw [visible_degree_sum] at hh
  have he : H.map (Function.Embedding.refl _) = H := by ext; simp
  rw [he] at hh
  have hlog : (H.card : ℝ) * Real.log ((N : ℝ)/H.card) ≤ N := by
    by_cases hc : H.card = 0
    · simp [hc]
    have hpos : 0 < (H.card : ℝ) := by positivity
    have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) / H.card)) hpos.le
    rw [mul_sub, mul_div_cancel₀ _ hpos.ne'] at hl
    linarith
  have hcard : 512 * (H.card : ℝ) ≤ N := by rw [hH]; exact_mod_cast hB
  have hdR : 512 ≤ (d : ℝ) := by exact_mod_cast hd
  have hr : 8 * ((shortRows a x).card : ℝ) ≤ N := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (d : ℝ))
    nlinarith [hsum.trans hh, mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (α := ℝ) d)]
  exact_mod_cast hr

theorem visible_restrict_budget (a : Fin B ↪ Fin N) (x : Fin M → RowSlice N d)
    (hCol : MatrixColumnDegreeBudget (visible (Function.Embedding.refl _) x) 8 N d) :
    MatrixColumnDegreeBudget (visible a x) 8 N d :=
  matrix_column_degree_budget_restrict (visible (Function.Embedding.refl _) x)
    (Function.Embedding.refl (Fin M)) a hCol

end Divergent

end CircularLaw
