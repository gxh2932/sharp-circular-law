import CircularLaw.DivAtomObstruction
import CircularLaw.CharacteristicRootShift

/-!
# Exchanging exactly one root under a common row displacement
-/

noncomputable section
open Classical Filter MeasureTheory
open scoped Topology BigOperators

namespace CircularLaw

namespace Dense

open Divergent
open scoped Matrix InnerProductSpace

open Polynomial

variable {n : ℕ}

def constant (n : ℕ) (a : ℂ) : Matrix (Fin n) (Fin n) ℂ := fun _ _ => a

theorem constant_charpoly (hn : 0 < n) (a : ℂ) :
    (constant n a).charpoly = X^(n-1) * (X - C ((n : ℂ)*a)) := by
  let U : Matrix (Fin n) (Fin 1) ℂ := fun _ _ => 1
  let V : Matrix (Fin 1) (Fin n) ℂ := fun _ _ => a
  have h : U * V = constant n a := by ext i j; simp [U,V,Matrix.mul_apply,constant]
  have hc : (V*U).charpoly = X - C ((n : ℂ)*a) := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Matrix.det_fin_one]
    simp [Matrix.mul_apply, U, V]
  rw [← h, Matrix.charpoly_mul_comm_of_le U V (by simpa using hn),hc,
      Fintype.card_fin, Fintype.card_fin]

theorem product_charpoly (A B P Q : Matrix (Fin n) (Fin n) ℂ)
    (hs : A+Q = B+P) (hp : A*Q = B*P) :
    A.charpoly * Q.charpoly = B.charpoly * P.charpoly := by
  apply Polynomial.funext
  intro z
  have h (L M : Matrix (Fin n) (Fin n) ℂ) :
      (z • 1 - L) * (z • 1 - M) = (z • 1) * (z • 1) - z • (L+M) + L*M := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_add]
    abel
  simp only [Polynomial.eval_mul, Matrix.eval_charpoly, matrix_scalar_eq_smul_one,
    ← Matrix.det_mul, h, hs, hp]

theorem one_exchange (hn : 0 < n) (A B : Matrix (Fin n) (Fin n) ℂ)
    (a b : ℂ) (ha : ∀ i, ∑ j, A i j = n*a) (hb : ∀ i, ∑ j, B i j = n*b)
    (hs : A + constant n b = B + constant n a) :
    A.charpoly.roots + {(n : ℂ)*b} = B.charpoly.roots + {(n : ℂ)*a} := by
  have hp : A * constant n b = B * constant n a := by
    ext i j
    simp only [Matrix.mul_apply,constant,← Finset.sum_mul,ha,hb]
    ring
  have he := product_charpoly A B _ _ hs hp
  rw [constant_charpoly hn, constant_charpoly hn, mul_left_comm A.charpoly,
    mul_left_comm B.charpoly] at he
  have h := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) he
  have hr := congrArg Polynomial.roots h
  rw [Polynomial.roots_mul (mul_ne_zero A.charpoly_monic.ne_zero (X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero B.charpoly_monic.ne_zero (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C] at hr
  exact hr

end Dense

end CircularLaw
