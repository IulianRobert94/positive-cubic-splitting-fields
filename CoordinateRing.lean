import PrimeCertificates
import Mathlib.LinearAlgebra.Matrix.Trace

namespace CubicCertificate
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def asMat (t h : ℤ) (a : Coeff) : Mat :=
  let s := t+h
  let x := a.1
  let y := a.2.1
  let z := a.2.2
  !![x, z, y+t*z;
     y, x-s*z, z-s*(y+t*z);
     z, y+t*z, x-s*z+t*(y+t*z)]

theorem mat_mult (t h : ℤ) (a b : Coeff) :
    asMat t h (mult t h 0 a b) = asMat t h a * asMat t h b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [asMat, mult, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem mat_step (t h : ℤ) (a : Coeff) :
    asMat t h (step t h 0 a) = asMat t h (0,1,0) * asMat t h a := by
  rw [← mat_mult]
  congr 1
  rcases a with ⟨x,y,z⟩
  simp [step, mult]

theorem mat_trace (t h : ℤ) (a : Coeff) :
    (asMat t h a).trace = tr t h a := by simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three,asMat,tr];ring

theorem mat_one (t h : ℤ) : asMat t h (1,0,0)=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [asMat]

def matrixUnit (t h : ℤ) : Matˣ where
  val := asMat t h (0,1,0)
  inv := asMat t h (t+h,-t,1)
  val_inv := by rw [← mat_mult, ← mat_one t h]; congr 1; simp [mult]
  inv_val := by rw [← mat_mult, ← mat_one t h]; congr 1; simp [mult]

theorem coordinates_nat (t h : ℤ) (n : ℕ) :
    asMat t h (xp t h 0 n) = (matrixUnit t h : Mat)^n := by
  simp only [xp, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast]
  induction n with
  | zero => simp [mat_one]
  | succ n ih =>
    rw [Function.iterate_succ_apply', mat_step, ih, pow_succ']
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem coordinates_neg (t h : ℤ) (n : ℕ) :
    asMat t h (xp t h 0 (Int.negSucc n)) = ((matrixUnit t h)⁻¹ : Matˣ).val^(n+1) := by
  simp only [xp, Int.negSucc_not_nonneg, ↓reduceIte, Int.natAbs_negSucc]
  have aux (k : ℕ) : asMat t h (Nat.iterate (mult t h 0 (t+h,-t,1)) k (1,0,0)) =
      ((matrixUnit t h)⁻¹ : Matˣ).val^k := by
    induction k with
    | zero => simp [mat_one]
    | succ k ih =>
      rw [Function.iterate_succ_apply', mat_mult, ih,pow_succ']
      rfl
  exact aux _

#print axioms coordinates_nat
#print axioms coordinates_neg
end CubicCertificate
