import CircularLaw.DivDeterministic
import CircularLaw.DivDistance

/-!
# Concentration of the singular counting function by principal interlacing
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Divergent

variable {n m k : ℕ} {t : ℝ}

theorem common_principal {A B : Matrix (Fin n) (Fin n) ℂ}
    (hB : Above B (k/2) t) (f : Fin m ↪ Fin n)
    (h : A.submatrix f f = B.submatrix f f) (hd : 4*(n-m) ≤ k) :
    Above A k t := by
  intro i hi
  have him : i < m := by omega
  have hij : i + 2*(n-m) < n-k/2 := by omega
  have hjn : i + 2*(n-m) < n := by omega
  have ha := principal_singular_value_le A f ⟨i,him⟩ ⟨i, by omega⟩ rfl
  rw [h] at ha
  have hb := ambient_singular_value_le_principal B f ⟨i,him⟩ ⟨_,hjn⟩ rfl
  rw [sv_near A (by omega : i < n)]
  have ht := hB _ hij
  rw [sv_near B hjn] at ht
  exact ht.trans (hb.trans ha)

theorem mask_sum {α : Type*} (x y : Fin n → α) :
    ∑ i, talagrandMask x y i =
      ((n - (Finset.univ.filter (fun i => x i = y i)).card : ℕ) : ℝ) := by
  have h : (Finset.univ.filter fun i => x i = y i).card ≤ n := by
    simpa using Finset.card_filter_le Finset.univ (fun i => x i = y i)
  rw [Nat.cast_sub h]
  have hh (i : Fin n) : talagrandMask x y i = 1 - (if x i = y i then 1 else 0 : ℝ) := by
    rw [talagrandMask_apply]
    split <;> simp
  simp only [hh, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_boole]

theorem amplify {α : Type*} [Fintype α] [Nonempty α] (hn : 0 < n)
    (A : (Fin n → α) → Matrix (Fin n) (Fin n) ℂ)
    (hr : ∀ x y i, x i = y i → ∀ j, A x i j = A y i j)
    (h : uniformProbability (fun x => ¬Above (A x) (k/2) t) ≤ 1/2) :
    uniformProbability (fun x => ¬Above (A x) k t) ≤ rankError n k := by
  apply separated hn (fun x => Above (A x) (k/2) t) _ h
  intro x hx y hy
  rw [mask_sum]
  let S := Finset.univ.filter (fun i => x i = y i)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm
  let f : Fin S.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  have he : (A x).submatrix f f = (A y).submatrix f f := by
    ext i j
    exact hr x y (f i) (Finset.mem_filter.mp (e i).property).2 (f j)
  have hd : ¬4*(n-S.card) ≤ k := fun hd => hx (common_principal hy f he hd)
  exact_mod_cast (lt_of_not_ge hd).le

theorem rankError_mono {m n j k : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hkj : k ≤ j) :
    rankError m j ≤ rankError n k := by
  unfold rankError
  have hM : 0 < (m : ℝ) := by exact_mod_cast hm
  gcongr

end Divergent

end CircularLaw
