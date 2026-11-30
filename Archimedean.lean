import PrimeCertificates
import Mathlib.Tactic

namespace CubicCertificate

/-- A real cubic unit with conjugates r and a±bi and small N(1−δ)
has trace in the finite range used in the certificate table. -/
theorem archimedean_bound {r a b : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hn : r*(a^2+b^2)=1) (hh : (1-r)*((1-a)^2+b^2) ≤ 120) :
    1/169 < r ∧ -27 < r+2*a ∧ r+2*a < 27 := by
  have hlo : 1/169 < r := by
    by_contra! h
    have hab : 169 ≤ a^2+b^2 := by
      by_contra! ha
      have := mul_lt_mul_of_pos_left ha hr
      nlinarith
    have hd : 144 ≤ (1-a)^2+b^2 := by
      by_cases ha : a≤13
      · nlinarith
      · have ha' : 0 ≤ (a-13)*(a+11) := mul_nonneg (by linarith) (by linarith)
        nlinarith [sq_nonneg b]
    have hb := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1-r)
    nlinarith
  have hu : a^2+b^2 < 169 := by
    by_contra! hu
    have := mul_le_mul_of_nonneg_left hu hr.le
    nlinarith
  have h1 : -13<a := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ -a-13 by linarith)
      (show 0 ≤ -a+13 by linarith),sq_nonneg b]
  have h2 : a<13 := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ a-13 by linarith)
      (show 0 ≤ a+13 by linarith),sq_nonneg b]
  exact ⟨hlo,by linarith,by linarith⟩

/-- Two non-real conjugates give exactly the negative-discriminant and
nonvanishing rational-root tests used to form the finite list. -/
theorem conjugate_tests {r a b T S : ℝ} (hr : 0 < r) (hb : b ≠ 0)
    (hT : T=r+2*a) (hS : S=2*r*a+a^2+b^2) (hN : r*(a^2+b^2)=1) :
    T^2*S^2-4*S^3-4*T^3-27+18*T*S < 0 ∧ -2-T-S≠0 := by
  let N := r*(a^2+b^2)
  have hd : T^2*S^2-4*S^3-4*T^3*N-27*N^2+18*T*S*N =
      -4*b^2*((a-r)^2+b^2)^2 := by rw [hT,hS]; dsimp [N]; ring
  have hn : N=1 := hN
  rw [hn] at hd
  simp only [mul_one, one_pow] at hd
  have hb' : 0 < b^2 := sq_pos_of_ne_zero hb
  have hh : 0 < (a-r)^2+b^2 := by positivity
  refine ⟨by rw [hd]; nlinarith [mul_pos hb' (sq_pos_of_pos hh)], ?_⟩
  have hpoly : -1-T-S-N = (-1-r)*((1+a)^2+b^2) := by
    rw [hT,hS]; dsimp [N]; ring
  rw [hn] at hpoly
  have hlt : (-1-r)*((1+a)^2+b^2)<0 := mul_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

#print axioms archimedean_bound
#print axioms conjugate_tests
end CubicCertificate
