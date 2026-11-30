import CubicNewton
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.PowModTotient

open Polynomial

namespace CubicTrace

def Shared (s t a b : ℕ) : Prop :=
  ∀ x : ℕ, (newtonPoly (a*x)).eval (-(s : ℚ)) = (newtonPoly (b*x)).eval (-(t : ℚ))

private lemma inverse_exponent {p b : ℕ} [hp : Fact p.Prime]
    (hb : ¬p ∣ b) (h : ℕ) : ∃ x : ℕ, 2 ≤ x ∧ b*x ≡ 1 [MOD p^h] := by
  have hc := (hp.out.coprime_iff_not_dvd.mpr hb).symm
  have hcp : b.Coprime (p^h) := hc.pow_right h
  have hm := Nat.ModEq.pow_totient hcp
  have hpow : 0 < p^h := pow_pos hp.out.pos _
  have ht : 0 < (p^h).totient := Nat.totient_pos.mpr hpow
  let y := b^((p^h).totient-1)
  have hy : b*y ≡ 1 [MOD p^h] := by
    change b*b^((p^h).totient-1) ≡ 1 [MOD p^h]
    rw [← pow_succ', show (p^h).totient-1+1 = (p^h).totient by omega]
    exact hm
  refine ⟨y+2*(p^h), by omega, ?_⟩
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_mul_modulus_modEq_iff]
  exact hy

private lemma exponents_eq_of_good_prime {p s t a b : ℕ} [hp : Fact p.Prime]
    (hs : 0 < s) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hsa : Sufficient p (padicValNat p s)) (hta : Sufficient p (padicValNat p t))
    (hpb : ¬p ∣ b) (shared : Shared s t a b) : a = b := by
  let L := a+b+1
  let H := L + padicValNat p s + 2*padicValNat p a
  obtain ⟨x, hx, hxb⟩ := inverse_exponent hpb H
  have hax : 2 ≤ a*x := by nlinarith
  have hbx : 2 ≤ b*x := by nlinarith
  have hA := (newton_trace_valuation hs hax hsa).2
  have hB := (newton_trace_valuation ht hbx hta).2
  rw [shared x] at hA
  rw [padicValNat.mul ha.ne' (by omega : x ≠ 0)] at hA
  rw [padicValNat.mul hb.ne' (by omega : x ≠ 0)] at hB
  have hdB : p^H ∣ b*x-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ b*x)).mp hxb.symm
  have hvB := (padicValNat_dvd_iff_le (p := p) (by omega : b*x-1 ≠ 0)).mp hdB
  have hvA : L ≤ padicValNat p (a*x-1) := by
    dsimp [H] at hvB
    omega
  have hdA := (padicValNat_dvd_iff_le (p := p) (by omega : a*x-1 ≠ 0)).mpr hvA
  have hA' : 1 ≡ a*x [MOD p^L] := (Nat.modEq_iff_dvd' (by omega)).mpr hdA
  have hB' : b*x ≡ 1 [MOD p^L] := hxb.of_dvd (pow_dvd_pow _ (by dsimp [H]; omega))
  have hab : a ≡ b [MOD p^L] := by
    calc
      a = a*1 := by simp
      _ ≡ a*(b*x) [MOD p^L] := hB'.symm.mul_left a
      _ = b*(a*x) := by ring
      _ ≡ b*1 [MOD p^L] := hA'.symm.mul_left b
      _ = b := by simp
  have hL : L < p^L := Nat.lt_pow_self hp.out.one_lt
  exact hab.eq_of_lt_of_lt (by dsimp [L] at hL ⊢; omega) (by dsimp [L] at hL ⊢; omega)

private lemma threshold_of_large_valuation {p s : ℕ} [hp : Fact p.Prime]
    (h : (120 : ℕ).factorization p < padicValNat p s) :
    Sufficient p (padicValNat p s) := by
  rw [Nat.factorization_def _ hp.out] at h
  by_cases h2 : p = 2
  · subst p
    have hb : 3 ≤ padicValNat 2 120 :=
      (padicValNat_dvd_iff_le (by decide : (120 : ℕ) ≠ 0)).mp (by decide)
    exact Or.inl ⟨rfl, by omega⟩
  by_cases h3 : p = 3
  · subst p
    have hb : 1 ≤ padicValNat 3 120 :=
      (padicValNat_dvd_iff_le (by decide : (120 : ℕ) ≠ 0)).mp (by decide)
    exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  by_cases h5 : p = 5
  · subst p
    have hb : 1 ≤ padicValNat 5 120 :=
      (padicValNat_dvd_iff_le (by decide : (120 : ℕ) ≠ 0)).mp (by decide)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  have hb : 7 ≤ p := by
    by_contra! hn
    have pp := hp.out
    interval_cases p <;> norm_num at *
  exact Or.inr (Or.inr (Or.inr ⟨hb, by omega⟩))

/-- The gcd obstruction for any two proportional power-trace sequences,
    with no assumptions about number fields. -/
theorem gcd_dvd_of_shared {s t a b : ℕ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hst : s ≠ t)
    (shared : Shared s t a b) : s.gcd t ∣ 120 := by
  have hg : s.gcd t ≠ 0 := Nat.gcd_ne_zero_left hs.ne'
  apply (Nat.factorization_le_iff_dvd hg (by decide)).mp
  intro p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    by_contra! hn
    have hs' := (Nat.factorization_le_iff_dvd hg hs.ne').mpr
      (Nat.gcd_dvd_left s t) p
    have ht' := (Nat.factorization_le_iff_dvd hg ht.ne').mpr
      (Nat.gcd_dvd_right s t) p
    have hsp := threshold_of_large_valuation (s := s)
      (by rw [← Nat.factorization_def _ hp]; exact lt_of_lt_of_le hn hs')
    have htp := threshold_of_large_valuation (s := t)
      (by rw [← Nat.factorization_def _ hp]; exact lt_of_lt_of_le hn ht')
    have he : a = b := by
      by_cases hpb : p ∣ b
      · have hpa : ¬p ∣ a := by
          intro hh
          have hd := Nat.dvd_gcd hh hpb
          rw [hc.gcd_eq_one] at hd
          exact hp.not_dvd_one hd
        exact (exponents_eq_of_good_prime ht hs hb ha htp hsp hpa (fun x => (shared x).symm)).symm
      · exact exponents_eq_of_good_prime hs ht ha hb hsp htp hpb shared
    subst b
    have ha1 : a = 1 := by simpa using hc.gcd_eq_one
    subst a
    have hh := shared 2
    norm_num [newtonPoly] at hh
    exact hst hh
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

/-- Vieta data for the three roots after the translation defining the unit. -/
structure UnitRoots (s : ℕ) where
  u : ℂ
  v : ℂ
  w : ℂ
  sum_eq : u+v+w = 3
  pairs_eq : u*v+u*w+v*w = 3+(s : ℂ)
  product_eq : u*v*w = 1

/-- Matched powers under the three embeddings imply the gcd obstruction. -/
theorem gcd_dvd_of_conjugate_powers {s t a b : ℕ}
    (U : UnitRoots s) (V : UnitRoots t) (hs : 0 < s) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hst : s ≠ t)
    (h1 : U.u^a = V.u^b) (h2 : U.v^a = V.v^b) (h3 : U.w^a = V.w^b) :
    s.gcd t ∣ 120 := by
  apply gcd_dvd_of_shared hs ht ha hb hc hst
  intro x
  apply Rat.cast_injective (α := ℂ)
  rw [← sum_powers_eq_newton s U.u U.v U.w U.sum_eq U.pairs_eq U.product_eq,
      ← sum_powers_eq_newton t V.u V.v V.w V.sum_eq V.pairs_eq V.product_eq]
  simp only [pow_mul, h1, h2, h3]

end CubicTrace

#print axioms CubicTrace.gcd_dvd_of_shared
#print axioms CubicTrace.gcd_dvd_of_conjugate_powers
