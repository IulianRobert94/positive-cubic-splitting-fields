import TraceValuation
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Complex.Basic

open Polynomial

namespace CubicTrace

noncomputable section

/-- Newton's power sums for the monic cubic with elementary symmetric
    functions 3, 3−X, 1. The sign of X is reversed at evaluation. -/
def newtonPoly : ℕ → ℚ[X]
  | 0 => 3
  | 1 => 3
  | 2 => 3 + C 2 * X
  | k + 3 => C 3 * newtonPoly (k + 2) - C 3 * newtonPoly (k + 1) +
       X * newtonPoly (k + 1) + newtonPoly k

def binCoeff (k j : ℕ) : ℕ := 2 * (k+j).choose (3*j) + (k+j-1).choose (3*j)

private lemma third_difference (n r : ℕ) :
    (n+3).choose (r+3) + 3 * (n+1).choose (r+3) =
      3*(n+2).choose (r+3) + n.choose (r+3) + n.choose r := by
  simp only [Nat.choose_succ_succ]
  simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd]
  omega

private lemma binCoeff_rec (k j : ℕ) :
    binCoeff (k+3) (j+1) + 3 * binCoeff (k+1) (j+1) =
      3 * binCoeff (k+2) (j+1) + binCoeff k (j+1) + binCoeff (k+1) j := by
  unfold binCoeff
  have h1 := third_difference (k+j+1) (3*j)
  have h2 := third_difference (k+j) (3*j)
  simp only [Nat.mul_add, Nat.mul_one] at *
  lia

@[simp] private lemma binCoeff_zero (k : ℕ) : binCoeff k 0 = 3 := by
  simp [binCoeff]

private lemma binCoeff_of_lt {k j : ℕ} (h : k < 2*j) : binCoeff k j = 0 := by
  unfold binCoeff
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

theorem newtonPoly_coeff (k j : ℕ) : (newtonPoly k).coeff j = (binCoeff k j : ℚ) := by
  induction k using Nat.strong_induction_on generalizing j with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · rcases j with _ | j
      · norm_num [newtonPoly]
      · rw [binCoeff_of_lt (by omega)]
        simp [newtonPoly]
    · rcases j with _ | j
      · norm_num [newtonPoly]
      · rw [binCoeff_of_lt (by omega)]
        simp [newtonPoly]
    · rcases j with _ | _ | j
      · norm_num [newtonPoly]
      · norm_num [newtonPoly, binCoeff]
      · rw [binCoeff_of_lt (by omega)]
        simp [newtonPoly]
    · rw [newtonPoly]
      simp only [coeff_add, coeff_sub, coeff_C_mul]
      rcases j with _ | j
      · rw [coeff_X_mul_zero, ih _ (by omega), ih _ (by omega), ih _ (by omega)]
        simp
      · rw [coeff_X_mul, ih _ (by omega), ih _ (by omega), ih _ (by omega), ih _ (by omega)]
        have hh : ((binCoeff (k+3) (j+1) : ℕ) : ℚ) + 3*(binCoeff (k+1) (j+1) : ℚ) =
            3*(binCoeff (k+2) (j+1) : ℚ) + (binCoeff k (j+1) : ℚ) +
            (binCoeff (k+1) j : ℚ) := by exact_mod_cast binCoeff_rec k j
        linarith

private lemma binCoeff_ratio {k j : ℕ} (hj : 1 ≤ j) :
    k * (k+j-1).choose (3*j-1) = j * binCoeff k j := by
  have h1 := Nat.add_one_mul_choose_eq (k+j-1) (3*j-1)
  have h2 := Nat.choose_succ_succ (k+j-1) (3*j-1)
  have hk : k+j-1+1 = k+j := by omega
  have hj' : 3*j-1+1 = 3*j := by omega
  rw [hk, hj'] at h1
  change (k+j-1+1).choose (3*j-1+1) =
    (k+j-1).choose (3*j-1) + (k+j-1).choose (3*j-1+1) at h2
  rw [hk, hj'] at h2
  unfold binCoeff
  rw [h2] at h1 ⊢
  nlinarith

private lemma binCoeff_term {k j s : ℕ} (hj : 1 ≤ j) :
    (binCoeff k j : ℚ) * (-(s : ℚ))^j = term s k j := by
  have hq : (k : ℚ) * ((k+j-1).choose (3*j-1) : ℚ) =
      (j : ℚ) * (binCoeff k j : ℚ) := by exact_mod_cast binCoeff_ratio hj
  have hj' : (j : ℚ) ≠ 0 := by positivity
  unfold term
  field_simp
  linear_combination - (-(s : ℚ))^j * hq

theorem newtonPoly_eval (s k : ℕ) :
    (newtonPoly k).eval (-(s : ℚ)) - 3 = traceSum s k := by
  have hd : (newtonPoly k).natDegree ≤ k/2 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [newtonPoly_coeff, binCoeff_of_lt (by omega), Nat.cast_zero]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range_succ']
  simp only [newtonPoly_coeff, binCoeff_zero, pow_zero, mul_one, Nat.cast_ofNat,
    add_sub_cancel_right]
  unfold traceSum
  apply Finset.sum_congr rfl
  intro i hi
  exact binCoeff_term (by omega)

theorem newton_trace_valuation {p s k : ℕ} [Fact p.Prime] (hs : 0 < s)
    (hk : 2 ≤ k) (ha : Sufficient p (padicValNat p s)) :
    (newtonPoly k).eval (-(s : ℚ)) - 3 ≠ 0 ∧
    padicValRat p ((newtonPoly k).eval (-(s : ℚ)) - 3) =
      (padicValNat p s : ℤ) + 2 * ↑(padicValNat p k)
      + ↑(padicValNat p (k-1)) - ↑(padicValNat p 2) := by
  rw [newtonPoly_eval]
  exact traceSum_valuation hs hk ha

/-- The polynomial evaluated at −s is the sum of the k-th powers of
    the three conjugates, expressed via their elementary symmetric functions. -/
theorem sum_powers_eq_newton (s : ℕ) (u v w : ℂ)
    (h1 : u+v+w = 3) (h2 : u*v + u*w + v*w = 3+(s : ℂ)) (h3 : u*v*w = 1)
    (k : ℕ) : u^k + v^k + w^k = (((newtonPoly k).eval (-(s : ℚ)) : ℚ) : ℂ) := by
  have root (z : ℂ) (hz : z = u ∨ z = v ∨ z = w) :
      z^3 - 3*z^2 + (3+(s : ℂ))*z - 1 = 0 := by
    rw [← h2, ← h1, ← h3]
    rcases hz with rfl | rfl | rfl <;> ring
  have hu := root u (by simp)
  have hv := root v (by simp)
  have hw := root w (by simp)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · norm_num [newtonPoly]
    · simpa [newtonPoly] using h1
    · norm_num [newtonPoly]
      linear_combination (u+v+w+3)*h1 - 2*h2
    · rw [newtonPoly]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X]
      push_cast
      rw [← ih (k+2) (by omega), ← ih (k+1) (by omega), ← ih k (by omega)]
      simp only [pow_succ]
      linear_combination u^k*hu + v^k*hv + w^k*hw

end
end CubicTrace

#print axioms CubicTrace.newton_trace_valuation
#print axioms CubicTrace.sum_powers_eq_newton
