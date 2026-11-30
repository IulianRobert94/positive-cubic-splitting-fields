import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

namespace PowerLifting

section Commutative
variable {R : Type*} [CommSemiring R]

/-- An exact second-order binomial expansion with an unspecified third-order remainder. -/
theorem taylor (x : R) (n : ℕ) : ∃ z : R,
    (1+x)^n = 1+(n:R)*x+(n.choose 2:R)*x^2+x^3*z := by
  induction n with
  | zero => refine ⟨0,?_⟩; simp
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨(n.choose 2:R)+(1+x)*z,?_⟩
    rw [pow_succ,hz,show (n+1).choose 2=n+n.choose 2 by
      rw [show 2=1+1 by rfl,Nat.choose_succ_succ,Nat.choose_one_right]]
    push_cast
    ring

theorem linear (x : R) (n : ℕ) : ∃ z : R, (1+x)^n=1+(n:R)*x+x^2*z := by
  obtain ⟨c,hc⟩ := taylor x n
  exact ⟨(n.choose 2:R)+x*c,by rw [hc];ring⟩

/-- A prime lift with room for the extra factors carried by m. -/
theorem prime_step {p : ℕ} (hp : p.Prime) (ho : 2<p) (m a : R) : ∃ z : R,
    (1+(p:R)*m*a)^p = 1+(p:R)^2*m*a+(p:R)^3*m*z := by
  obtain ⟨h,hh⟩ := hp.dvd_choose_self (by decide : 2≠0) ho
  obtain ⟨c,hc⟩ := taylor ((p:R)*m*a) p
  refine ⟨(h:R)*m*a^2+m^2*a^3*c,?_⟩
  rw [hc,hh,Nat.cast_mul]
  ring

theorem prime_power {p : ℕ} (hp : p.Prime) (ho : 2<p) (B : R) (v : ℕ) : ∃ z : R,
    (1+(p:R)*B)^(p^v) = 1+(p:R)*(p:R)^v*B+(p:R)^2*(p:R)^v*z := by
  induction v with
  | zero => exact ⟨0,by simp⟩
  | succ v ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨c,hc⟩ := prime_step hp ho ((p:R)^v) (B+(p:R)*z)
    refine ⟨z+c,?_⟩
    rw [pow_succ p v,pow_mul,hz,show 1+(p:R)*(p:R)^v*B+(p:R)^2*(p:R)^v*z = 1+(p:R)*(p:R)^v*(B+(p:R)*z) by ring,hc,pow_succ]
    ring

theorem general_comm {p : ℕ} (hp : p.Prime) (ho : 2<p) (B : R) (v u : ℕ) : ∃ z : R,
    (1+(p:R)*B)^(p^v*u) = 1+(p:R)^(v+1)*(u:R)*B+(p:R)^(v+2)*z := by
  obtain ⟨c,hc⟩ := prime_power hp ho B v
  obtain ⟨z,hz⟩ := linear ((p:R)*(p:R)^v*(B+(p:R)*c)) u
  refine ⟨(u:R)*c+(p:R)^v*(B+(p:R)*c)^2*z,?_⟩
  rw [pow_mul,hc,show 1+(p:R)*(p:R)^v*B+(p:R)^2*(p:R)^v*c=1+(p:R)*(p:R)^v*(B+(p:R)*c) by ring,hz]
  simp only [pow_add,pow_one]
  ring
end Commutative

/-- Works for noncommutative semirings, in particular integral matrices. The split j=p^v*u
is arbitrary. Exact p-adic valuation is needed only when one also wants the leading
coefficient to be nonzero modulo p. -/
theorem lift {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime) (ho : 2<p)
    (B : R) (v u : ℕ) : ∃ z : R,
    (1+(p:R)*B)^(p^v*u) = 1+(p:R)^(v+1)*(u:R)*B+(p:R)^(v+2)*z := by
  let ev : Polynomial ℕ →+* R :=
    Polynomial.eval₂RingHom' (Nat.castRingHom R) B (fun n => Nat.cast_commute n B)
  have hX : ev Polynomial.X=B := Polynomial.eval₂_X _ _
  obtain ⟨c,hc⟩ := general_comm hp ho (Polynomial.X : Polynomial ℕ) v u
  refine ⟨ev c,?_⟩
  have h := congrArg ev hc
  simpa only [map_pow,map_add,map_mul,map_one,map_natCast,hX] using h

/-- The leading term with the exact valuation and unit part of the integer exponent. -/
theorem lift_valuation {R : Type*} [Semiring R] {p : ℕ} (hp : p.Prime) (ho : 2<p)
    (B : R) (j : ℕ) : ∃ z : R,
    (1+(p:R)*B)^j = 1+(p:R)^(j.factorization p+1)*((j/p^(j.factorization p):ℕ):R)*B+
      (p:R)^(j.factorization p+2)*z := by
  simpa only [Nat.ordProj_mul_ordCompl_eq_self] using
    (lift hp ho B (j.factorization p) (j/p^(j.factorization p)))

theorem congruence {R : Type*} [Ring R] {p : ℕ} (hp : p.Prime) (ho : 2<p)
    {A B : R} (hA : A=1+(p:R)*B) (j : ℕ) :
    (p:R)^(j.factorization p+2) ∣ A^j-1-(p:R)^(j.factorization p+1)*
      ((j/p^(j.factorization p):ℕ):R)*B := by
  obtain ⟨z,hz⟩ := lift_valuation hp ho B j
  refine ⟨z,?_⟩
  rw [hA,hz]
  abel

#print axioms lift
#print axioms lift_valuation
#print axioms congruence
end PowerLifting
