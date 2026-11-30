import Lifting

namespace PowerLifting

variable {R : Type*} [Ring R]

private theorem positiveCoeff {p m : ℕ} (hp : p.Prime) (ho : 2<p) (hm : m≠0) (B : R) :
    ∃ q u : ℤ, ∃ E : R, q≠0 ∧ (p:ℤ)∣q ∧ ¬(p:ℤ)∣u ∧
    (1+(p:ℤ) • B)^m = 1+q • (u • B+(p:ℤ) • E) := by
  let v := m.factorization p
  let u := m/p^v
  obtain ⟨E,hE⟩ := lift_valuation hp ho B m
  refine ⟨(p:ℤ)^(v+1),u,E,pow_ne_zero _ (by exact_mod_cast hp.ne_zero),
    ⟨(p:ℤ)^v, by rw [pow_succ];ring⟩,?_,?_⟩
  · exact fun h => Nat.not_dvd_ordCompl hp hm (Int.natCast_dvd_natCast.mp h)
  · change (1+(p:R)*B)^m=1+(p:R)^(v+1)*(u:R)*B+(p:R)^(v+2)*E at hE
    simpa only [zsmul_eq_mul,Int.cast_natCast,Int.cast_pow,mul_add,
      show (p:R)^(v+2)=(p:R)^(v+1)*(p:R) by rw [pow_succ (p:R) (v+1)],mul_assoc,add_assoc] using hE

private theorem inverseCoeff {p : ℕ} (A : Rˣ) (B : R) (hA : (A:R)=1+(p:ℤ) • B) :
    ∃ W : R, ((A⁻¹:Rˣ):R)=1+(p:ℤ) • (-B+(p:ℤ) • W) := by
  let V : R := ↑(A⁻¹)
  have h : V + (p:ℤ) • (V*B) = 1 := by
    have hv := A.inv_mul
    rw [hA,mul_add,mul_one,mul_smul_comm] at hv
    exact hv
  have hV : V=1-(p:ℤ) • (V*B) := eq_sub_of_add_eq h
  have hVB : V*B=B-(p:ℤ) • ((V*B)*B) := by
    conv_lhs => rw [hV]
    rw [sub_mul,one_mul,smul_mul_assoc]
  refine ⟨(V*B)*B,?_⟩
  change V=_
  calc
    V = 1-(p:ℤ) • (V*B) := hV
    _ = 1-(p:ℤ) • (B-(p:ℤ) • ((V*B)*B)) := by conv_lhs => rw [hVB]
    _ = _ := by rw [smul_sub,smul_add,smul_neg];abel

/-- For either sign of a nonzero exponent, the leading coefficient modulo p is a unit
multiple of B. The scalar q is nonzero and divisible by p. -/
theorem signed {p : ℕ} (hp : p.Prime) (ho : 2<p) (A : Rˣ) (B : R)
    (hA : (A:R)=1+(p:ℤ) • B) (j : ℤ) (hj : j≠0) :
    ∃ q u : ℤ, ∃ E : R, q≠0 ∧ (p:ℤ)∣q ∧ ¬(p:ℤ)∣u ∧
    ((A^j:Rˣ):R)=1+q • (u • B+(p:ℤ) • E) := by
  cases j with
  | ofNat m =>
    have hm : m≠0 := by rintro rfl;exact hj rfl
    simpa only [Int.ofNat_eq_natCast,zpow_natCast,Units.val_pow_eq_pow_val,hA] using
      positiveCoeff hp ho hm B
  | negSucc m =>
    obtain ⟨W,hW⟩ := inverseCoeff A B hA
    obtain ⟨q,u,E,hq,hd,hu,hL⟩ := positiveCoeff hp ho (Nat.succ_ne_zero m) (-B+(p:ℤ) • W)
    refine ⟨q,-u,u • W+E,hq,hd,by simpa using hu,?_⟩
    rw [zpow_negSucc,←inv_pow,Units.val_pow_eq_pow_val,hW,hL]
    apply congrArg (fun X : R => 1+q • X)
    simp only [smul_add,smul_neg,neg_smul]
    rw [smul_comm u (p:ℤ) W]
    abel

#print axioms signed
end PowerLifting
