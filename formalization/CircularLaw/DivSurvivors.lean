import CircularLaw.DivBaseDistance

/-!
# Row deletion and a deterministic lower bound from the negative second moment
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {n M m k r : ℕ}

theorem finite_distance_restrict (x : Fin M → EuclideanSpace ℂ (Fin n)) (g : Fin m ↪ Fin M)
    (i : Fin m) : finiteRowDistance x (g i) ≤ finiteRowDistance (fun j => x (g j)) i := by
  have h : finiteRowSpanExcept (fun j => x (g j)) i ≤ finiteRowSpanExcept x (g i) := by
    apply Submodule.span_mono
    rintro _ ⟨j,hj,rfl⟩
    have hij : j ≠ i := by simpa using hj
    exact ⟨g j, by simp [hij,g.injective.eq_iff],rfl⟩
  exact Metric.infDist_le_infDist_of_subset h ⟨0,Submodule.zero_mem _⟩

def nearRows (A : Matrix (Fin m) (Fin M) ℂ) (R : ℝ) :=
  Finset.univ.filter (fun i => finiteRowDistance (complexConjugateRows A) i < R)

theorem survivors (A : Matrix (Fin M) (Fin M) ℂ) (f : Fin m ↪ Fin M)
    {R : ℝ} (h : (nearRows (matrixRowRestriction A f) R).card ≤ r) :
    ∃ (s : ℕ) (g : Fin s ↪ Fin M), m-r ≤ s ∧
      ∀ i, R ≤ finiteRowDistance (complexConjugateRows (matrixRowRestriction A g)) i := by
  let B := matrixRowRestriction A f
  let S := (nearRows B R)ᶜ
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm
  let u : Fin S.card ↪ Fin m := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨S.card, u.trans f, ?_, fun i => ?_⟩
  · rw [show S.card = m - (nearRows B R).card by simp [S, Finset.card_compl]]
    exact Nat.sub_le_sub_left h m
  · have h0 : u i ∉ nearRows B R := Finset.mem_compl.mp (e i).property
    have he : R ≤ finiteRowDistance (complexConjugateRows B) (u i) :=
      le_of_not_gt fun hx => h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    exact he.trans (finite_distance_restrict (complexConjugateRows B) u i)

theorem above_of_few (A : Matrix (Fin M) (Fin M) ℂ) (f : Fin m ↪ Fin M)
    (hr : 3*r ≤ k/2) (hm : M ≤ m+r) (hM : M ≤ n)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hSq : t^2 * n ≤ R^2 * r)
    (h : (nearRows (matrixRowRestriction A f) R).card ≤ r) :
    Above A (k/2) t := by
  obtain ⟨s,g,hs,hg⟩ := survivors A f h
  have hs' : s ≤ M := by simpa using Fintype.card_le_of_embedding g
  intro i hi
  have his : i < s := by omega
  have hiM : i < M := by omega
  have hl : r ≤ s-i := by omega
  have hD := square_singular_square_bound_of_restricted_row_distances A g (sq_pos_of_pos hR)
    (fun j => pow_le_pow_left₀ hR.le (hg j) 2) ⟨i,his⟩ ⟨i,hiM⟩ rfl
  apply (sq_le_sq₀ ht.le (sv_nonneg A i)).mp
  rw [sv_near _ hiM]
  apply le_trans _ hD
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < s by omega) : (0 : ℝ) < s)]
  have h1 := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (hs'.trans hM)) (sq_nonneg t)
  exact h1.trans (hSq.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (sq_nonneg R)))

end Divergent

end CircularLaw
