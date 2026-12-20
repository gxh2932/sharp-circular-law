import CircularLaw.DenseCompare
import CircularLaw.FreshRowGaussianProbability

/-!
# Telescoping the exact product of two fixed-weight models
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

variable {m n a d : ℕ} {η : ℝ}

abbrev Sample (n d a : ℕ) := Fin n → RowSlice n d × RowSlice n a

def hybrid (u : Fin n → EuclideanSpace ℂ (Fin n)) (k : ℕ)
    (x : Sample n d a) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (if i.val < k then row (bulkRoot n d) (u i) (x i).1
    else row (Real.sqrt a) (u i) (x i).2) j

def hybridLog (u : Fin n → EuclideanSpace ℂ (Fin n)) (η : ℝ) (k : ℕ)
    (x : Sample n d a) := regularizedRowPotential (hybrid u k x) η

def rest (u : Fin (m+1) → EuclideanSpace ℂ (Fin (m+1))) (i : Fin (m+1)) (x : Sample (m+1) d a) :
    Matrix (Fin m) (Fin (m+1)) ℂ := fun j => hybrid u i.val x (i.succAbove j)

theorem single_change (u : Fin (m+1) → EuclideanSpace ℂ (Fin (m+1))) (i : Fin (m+1))
    (x : Sample (m+1) d a) (y : RowSlice (m+1) d × RowSlice (m+1) a) (hη : 0 < η) :
    hybridLog u η (i.val+1) (Function.update x i y) -
      hybridLog u η i.val (Function.update x i y) =
      logRow (hybridConjugateComparisonMatrix (rest u i x) η) η (bulkRoot (m+1) d) (u i) y.1 -
      logRow (hybridConjugateComparisonMatrix (rest u i x) η) η (Real.sqrt a) (u i) y.2 := by
  have hr (k : ℕ) (hk : i.val ≤ k) (hk' : k ≤ i.val+1) :
      (fun j => hybrid u k (Function.update x i y) (i.succAbove j)) = rest u i x := by
    funext j l
    have hn : (i.succAbove j).val ≠ i.val := fun h => i.succAbove_ne j (Fin.ext h)
    have hl : (i.succAbove j).val < k ↔ (i.succAbove j).val < i.val := by omega
    simp only [hybrid, rest, hl, Function.update_of_ne (i.succAbove_ne j)]
  unfold hybridLog
  rw [regularizedRowPotential_isolate_row _ i, hr _ (by omega) le_rfl,
    regularizedRowPotential_isolate_row (hybrid u i.val _) i, hr _ le_rfl (by omega),
    regularizedRowPotential_inserted _ hη, regularizedRowPotential_inserted _ hη,
    add_sub_add_left_eq_sub]
  have hl : WithLp.toLp 2 (hybrid u (i.val+1) (Function.update x i y) i) =
      row (bulkRoot (m+1) d) (u i) y.1 := by ext; simp [hybrid]
  have hg : WithLp.toLp 2 (hybrid u i.val (Function.update x i y) i) =
      row (Real.sqrt a) (u i) y.2 := by ext; simp [hybrid]
  rw [hl,hg]
  rfl

theorem expected_change (ha : 0 < a) (had : a ≤ d) (hdn : 2*d ≤ n) (hη : 0 < η)
    (u : Fin n → EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    finiteMean (fun x : Sample n d a =>
      |hybridLog u η (i.val+1) x - hybridLog u η i.val x|) ≤ compareCost n d a η := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    letI : Nonempty (RowSlice (n+1) d) := rowSlice_nonempty (by omega)
    letI : Nonempty (RowSlice (n+1) a) := rowSlice_nonempty (by omega)
    rw [finiteMean_resample_coordinate i]
    refine (finiteMean_mono (g := fun _ => _) ?_).trans_eq (finiteMean_const _)
    intro x
    simp_rw [single_change u i x _ hη]
    exact compare_row ha had hdn (hybridConjugateComparisonMatrix_positive_contraction _ hη)
      hη (u i)

theorem telescope {Ω : Type*} [Fintype Ω] (f : ℕ → Ω → ℝ) {c : ℝ}
    (h : ∀ i : Fin n, finiteMean (fun x => |f (i.val+1) x - f i.val x|) ≤ c)
    (k : ℕ) (hk : k ≤ n) : finiteMean (fun x => |f k x - f 0 x|) ≤ k*c := by
  induction k with
  | zero => simp [finiteMean]
  | succ k ih =>
    refine (finiteMean_mono (fun x => abs_sub_le (f (k+1) x) (f k x) (f 0 x))).trans ?_
    rw [finiteMean_add]
    exact (add_le_add (h ⟨k,hk⟩) (ih (by omega))).trans_eq (by push_cast; ring)

def centered (c : ℝ) (u : Fin n → EuclideanSpace ℂ (Fin n))
    (x : RowSliceMatrix n d) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => row c (u i) (x i) j

theorem full_hybrid (ha : 0 < a) (had : a ≤ d) (hdn : 2*d ≤ n) (hη : 0 < η)
    (u : Fin n → EuclideanSpace ℂ (Fin n)) :
    finiteMean (fun x : Sample n d a =>
      |regularizedRowPotential (centered (bulkRoot n d) u (fun i => (x i).1)) η -
      regularizedRowPotential (centered (Real.sqrt a) u (fun i => (x i).2)) η|) ≤
        (n : ℝ) * compareCost n d a η := by
  have h := telescope (Ω := Sample n d a) (hybridLog u η) (expected_change ha had hdn hη u) n le_rfl
  have hf (x : Sample n d a) : hybrid u n x =
      centered (bulkRoot n d) u (fun i => (x i).1) := by
    ext i j
    simp [hybrid, centered, i.isLt]
  have hg (x : Sample n d a) : hybrid u 0 x =
      centered (Real.sqrt a) u (fun i => (x i).2) := by ext; simp [hybrid, centered]
  simpa only [hybridLog, hf, hg] using h

end Dense

end CircularLaw
