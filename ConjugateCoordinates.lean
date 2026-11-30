import PrimeCertificates

namespace CubicCertificate

private def ev (a : Coeff) (x : ℂ) := (a.1:ℂ) + (a.2.1:ℂ)*x + (a.2.2:ℂ)*x^2

def rootOf (t h : ℤ) (x : ℂ) := x^3 - (t:ℂ)*x^2 + ((t+h:ℤ):ℂ)*x-1 = 0

private theorem ev_step {t h : ℤ} {x : ℂ} (hx : rootOf t h x) (a : Coeff) :
    ev (step t h 0 a) x = x * ev a x := by
  unfold rootOf at hx
  simp [ev,step]
  push_cast at *
  linear_combination -(a.2.2:ℂ)*hx

private theorem ev_inv_step {t h : ℤ} {x : ℂ} (hx : rootOf t h x) (a : Coeff) :
    ev (mult t h 0 (t+h,-t,1) a) x = x⁻¹ * ev a x := by
  have hh : x≠0 := by rintro rfl; norm_num [rootOf] at hx
  unfold rootOf at hx
  apply (mul_left_cancel₀ hh)
  rw [← mul_assoc,mul_inv_cancel₀ hh,one_mul]
  simp [ev,mult]
  push_cast at *
  linear_combination (a.1:ℂ)*hx

theorem xp_value {t h : ℤ} {x : ℂ} (hx : rootOf t h x) (k : ℤ) :
    ev (xp t h 0 k) x = x^k := by
  cases k with
  | ofNat n =>
    simp only [xp,Int.ofNat_eq_natCast,Int.natCast_nonneg, ↓reduceIte,Int.natAbs_natCast,zpow_natCast]
    induction n with
    | zero => simp [ev]
    | succ n ih => rw [Function.iterate_succ_apply',ev_step hx,ih,pow_succ']
  | negSucc n =>
    simp only [xp,Int.negSucc_not_nonneg,↓reduceIte, Int.natAbs_negSucc,zpow_negSucc]
    have aux (i : ℕ) : ev (Nat.iterate (mult t h 0 (t+h,-t,1)) i (1,0,0)) x = x⁻¹ ^i := by
      induction i with
      | zero => simp [ev]
      | succ i ih => rw [Function.iterate_succ_apply',ev_inv_step hx,ih,pow_succ']
    rw [aux,inv_pow]

theorem trace_conjugates {t h : ℤ} {x y z : ℂ} (hs : x+y+z=(t:ℂ))
    (hl : x*y+x*z+y*z=(t:ℂ)+(h:ℂ))
    (hx : rootOf t h x) (hy : rootOf t h y) (hz : rootOf t h z) (k : ℤ) :
    (tr t h (xp t h 0 k):ℂ) = x^k+y^k+z^k := by
  rw [← xp_value hx k,← xp_value hy k,← xp_value hz k]
  generalize xp t h 0 k = a
  unfold tr ev
  push_cast
  linear_combination -(a.2.1:ℂ)*hs -
    (a.2.2:ℂ)*(x+y+z+(t:ℂ))*hs + 2*(a.2.2:ℂ)*hl

#print axioms trace_conjugates
end CubicCertificate
