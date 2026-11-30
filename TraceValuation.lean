import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace CubicTrace

/-- The sufficiency thresholds for the valuations of the parameter. -/
def Sufficient (p a : ℕ) : Prop :=
  (p = 2 ∧ 4 ≤ a) ∨ (p = 3 ∧ 2 ≤ a) ∨
  (p = 5 ∧ 2 ≤ a) ∨ (7 ≤ p ∧ 1 ≤ a)

private theorem exact_val {p n r : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    (lo : p ^ r ∣ n) (hi : ¬ p ^ (r+1) ∣ n) : padicValNat p n = r := by
  rw [padicValNat_dvd_iff_le hn] at lo hi
  omega

/-- Strict domination of each higher term of the finite trace formula. -/
theorem factorial_valuation_gap {p a j : ℕ} [Fact p.Prime]
    (ha : Sufficient p a) (hj : 2 ≤ j) :
    padicValNat p (3 * j).factorial < a * (j - 1) + padicValNat p 6 := by
  have hb := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p
    (n := 3 * j) (by omega)
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨hp, ha⟩
  · have hv : padicValNat 2 6 = 1 := exact_val (by decide) (by decide) (by decide)
    rw [hv]
    have hm := Nat.mul_le_mul_right (j - 1) ha
    by_cases he : j = 2
    · subst j
      have hh : padicValNat 2 (3 * 2).factorial = 4 :=
        exact_val (by decide) (by decide) (by decide)
      rw [hh]
      omega
    · simp only [Nat.reduceSub, one_mul] at hb
      omega
  · have hv : padicValNat 3 6 = 1 := exact_val (by decide) (by decide) (by decide)
    rw [hv]
    have hm := Nat.mul_le_mul_right (j - 1) ha
    norm_num at hb
    omega
  · have hm := Nat.mul_le_mul_right (j - 1) ha
    norm_num at hb
    omega
  · have hm := Nat.mul_le_mul_right (j - 1) ha
    have hs : 6 ≤ p - 1 := by omega
    have ht := Nat.mul_le_mul_right (padicValNat p (3 * j).factorial) hs
    omega

/-- A higher term after removing the common leading term. The positive integer
    multiplier is the remaining product of consecutive integers. -/
def correction (s j r : ℕ) : ℚ :=
  (6 * (-(s : ℚ)) ^ (j-1) / ((3*j).factorial : ℚ)) * r

theorem correction_val_pos {p s j r : ℕ} [Fact p.Prime] (hs : 0 < s)
    (hr : 0 < r) (ha : Sufficient p (padicValNat p s)) (hj : 2 ≤ j) :
    0 < padicValRat p (correction s j r) := by
  have hg := factorial_valuation_gap ha hj
  have hs' : (s : ℚ) ≠ 0 := by positivity
  have hr' : (r : ℚ) ≠ 0 := by positivity
  have hf : (((3 * j).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have hn : (-(s : ℚ)) ^ (j-1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hs')
  have hn' : 6 * (-(s : ℚ)) ^ (j-1) ≠ 0 := mul_ne_zero (by norm_num) hn
  have hg' : (padicValNat p (3*j).factorial : ℤ) <
      ((padicValNat p s : ℤ) * (↑(j-1) : ℤ) + ↑(padicValNat p 6)) := by
    exact_mod_cast hg
  unfold correction
  rw [padicValRat.mul (div_ne_zero hn' hf) hr', padicValRat.div hn' hf,
      padicValRat.mul (by norm_num) hn, padicValRat.pow, padicValRat.neg,
      padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat]
  have h6 : padicValRat p 6 = (padicValNat p 6 : ℤ) := padicValRat.of_nat
  rw [h6, mul_comm (↑(j - 1) : ℤ) (↑(padicValNat p s) : ℤ)]
  omega

theorem correction_sum_is_unit {p s : ℕ} [Fact p.Prime] (hs : 0 < s)
    (ha : Sufficient p (padicValNat p s)) (N : ℕ) (r : ℕ → ℕ)
    (hr : ∀ i, i < N → 0 < r i) :
    let u := 1 + ∑ i ∈ Finset.range N, correction s (i+2) (r i)
    u ≠ 0 ∧ padicValRat p u = 0 := by
  let c (i : ℕ) := correction s (i+2) (r i)
  change (1 + ∑ i ∈ Finset.range N, c i) ≠ 0 ∧
    padicValRat p (1 + ∑ i ∈ Finset.range N, c i) = 0
  by_cases hz : ∑ i ∈ Finset.range N, c i = 0
  · simp [hz]
  have hp : 0 < padicValRat p (∑ i ∈ Finset.range N, c i) :=
    padicValRat.sum_pos_of_pos (fun i hi => correction_val_pos hs (hr i hi) ha (by omega)) hz
  have hu : (1 + ∑ i ∈ Finset.range N, c i) ≠ 0 := by
    intro h
    have hh : ∑ i ∈ Finset.range N, c i = -1 := by linarith
    simp [hh] at hp
  refine ⟨hu, ?_⟩
  rw [padicValRat.add_eq_of_lt hu one_ne_zero hz (by simpa using hp), padicValRat.one]

/-- The two finite products left after extracting the factors k and k−1. -/
def remaining (k j : ℕ) : ℕ :=
  (k+j-1).descFactorial (j-1) * (k-2).descFactorial (2*j-2)

theorem remaining_pos {k j : ℕ} (hj : 1 ≤ j) (hjk : 2*j ≤ k) :
    0 < remaining k j := by
  unfold remaining
  exact Nat.mul_pos (Nat.descFactorial_pos.mpr (by omega))
    (Nat.descFactorial_pos.mpr (by omega))

theorem binomial_factors {k j : ℕ} (hj : 1 ≤ j) :
    (3*j-1).factorial * (k+j-1).choose (3*j-1) = k * (k-1) * remaining k j := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  have h1 := Nat.descFactorial_mul_descFactorial (n := k+j-1)
    (k := j-1) (m := 3*j-1) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial (n := k)
    (k := 2) (m := 2*j) (by omega)
  rw [show k+j-1-(j-1) = k by omega, show 3*j-1-(j-1) = 2*j by omega] at h1
  rw [← h1, ← h2]
  simp only [remaining, Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.sub_zero, Nat.mul_one]
  ring

/-- A single summand of the finite logarithmic trace formula. -/
def term (s k j : ℕ) : ℚ :=
  (k : ℚ) * (-(s : ℚ))^j / (j : ℚ) * ((k+j-1).choose (3*j-1) : ℚ)

def leading (s k : ℕ) : ℚ := -(s : ℚ) * k^2 * (k-1 : ℕ) / 2

theorem term_eq {s k j : ℕ} (hj : 1 ≤ j) :
    term s k j = leading s k * correction s j (remaining k j) := by
  have hf : ((3*j-1).factorial : ℚ) * ((k+j-1).choose (3*j-1) : ℚ) =
      (k : ℚ) * (k-1 : ℕ) * (remaining k j : ℚ) := by exact_mod_cast binomial_factors hj
  have hx : ((3*j).factorial : ℚ) = 3 * (j : ℚ) * ((3*j-1).factorial : ℚ) := by
    have hn : (3*j).factorial = 3*j*(3*j-1).factorial := by
      conv_lhs => rw [show 3*j = (3*j-1)+1 by omega, Nat.factorial_succ]
      congr 1
      omega
    exact_mod_cast hn
  have hj' : (j : ℚ) ≠ 0 := by positivity
  have hf' : (((3*j-1).factorial : ℕ) : ℚ) ≠ 0 := by positivity
  have he : (-(s : ℚ))^j = (-(s : ℚ))^(j-1) * (-(s : ℚ)) := by
    conv_lhs => rw [show j = (j-1)+1 by omega, pow_succ]
  unfold term leading correction
  rw [he, hx]
  field_simp
  linear_combination -(s : ℚ) * (-(s : ℚ))^(j-1) * (k : ℚ) * 6 * hf

/-- The coefficient of degree k after multiplying the formal logarithmic
    trace identity by k. The inner summation index corresponds to j=i+1. -/
def traceSum (s k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k/2), term s k (i+1)

theorem traceSum_factors {s k : ℕ} (hk : 2 ≤ k) :
    traceSum s k = leading s k *
      (1 + ∑ i ∈ Finset.range (k/2-1), correction s (i+2) (remaining k (i+2))) := by
  unfold traceSum
  conv_lhs =>
    rw [show k/2 = (k/2-1)+1 by omega, Finset.sum_range_succ']
  have h0 : term s k 1 = leading s k := by
    rw [term_eq (by omega)]
    simp [correction, remaining, Nat.factorial]
  simp only [Nat.zero_add, h0]
  have hh (i : ℕ) : term s k (i+1+1) =
      leading s k * correction s (i+2) (remaining k (i+2)) := term_eq (by omega)
  simp_rw [hh]
  rw [← Finset.mul_sum]
  ring

/-- The full valuation of the explicit binomial sum for every k ≥ 2,
    together with its nonvanishing. -/
theorem traceSum_valuation {p s k : ℕ} [Fact p.Prime] (hs : 0 < s)
    (hk : 2 ≤ k) (ha : Sufficient p (padicValNat p s)) :
    traceSum s k ≠ 0 ∧
    padicValRat p (traceSum s k) = (padicValNat p s : ℤ) + 2 * ↑(padicValNat p k)
      + ↑(padicValNat p (k-1)) - ↑(padicValNat p 2) := by
  have hu := correction_sum_is_unit hs ha (k/2-1) (fun i => remaining k (i+2))
    (fun i hi => remaining_pos (by omega) (by omega))
  have hs' : (s : ℚ) ≠ 0 := by positivity
  have hk' : (k : ℚ) ≠ 0 := by positivity
  have hm : 0 < k-1 := by omega
  have hm' : ((k-1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hl : leading s k ≠ 0 := by
    unfold leading
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs')
      (pow_ne_zero _ hk')) hm') (by norm_num)
  rw [traceSum_factors hk, padicValRat.mul hl hu.1, hu.2, add_zero]
  refine ⟨mul_ne_zero hl hu.1, ?_⟩
  unfold leading
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs') (pow_ne_zero _ hk')) hm')
        (by norm_num),
      padicValRat.mul (mul_ne_zero (neg_ne_zero.mpr hs') (pow_ne_zero _ hk')) hm',
      padicValRat.mul (neg_ne_zero.mpr hs') (pow_ne_zero _ hk'), padicValRat.pow,
      padicValRat.neg, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat]
  have h2 : padicValRat p 2 = (padicValNat p 2 : ℤ) := padicValRat.of_nat
  rw [h2]
  norm_num

end CubicTrace

#print axioms CubicTrace.factorial_valuation_gap
#print axioms CubicTrace.correction_val_pos
#print axioms CubicTrace.correction_sum_is_unit
#print axioms CubicTrace.traceSum_valuation
