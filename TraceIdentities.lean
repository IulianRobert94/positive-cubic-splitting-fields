import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace TraceClassification
abbrev M := Matrix (Fin 3) (Fin 3) ℤ

def e2 (C : M) : ℤ := C 0 0*C 1 1-C 0 1*C 1 0 +
  C 0 0*C 2 2-C 0 2*C 2 0 + C 1 1*C 2 2-C 1 2*C 2 1

theorem determinant_expansion (C : M) (q : ℤ) :
    (1+q • C).det = 1+q*C.trace+q^2*e2 C+q^3*C.det := by
  simp only [Matrix.det_fin_three,Matrix.trace_fin_three,e2,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
  simp only [if_pos rfl,if_neg (by decide : (0:Fin 3)≠1),if_neg (by decide : (0:Fin 3)≠2),if_neg (by decide : (1:Fin 3)≠0),if_neg (by decide : (1:Fin 3)≠2),if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  simp only [zsmul_eq_mul,Int.cast_id,if_true,if_false]
  ring

theorem e2_expansion (B E : M) (u p : ℤ) :
    e2 (u • B + p • E) = u^2*e2 B+p*(u*(e2 (B+E)-e2 B-e2 E)+p*e2 E) := by
  simp only [e2,Matrix.add_apply,Matrix.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring

theorem e2_nonzero_mod {p : ℕ} (hp : p.Prime) (B E : M) (u : ℤ)
    (hB : ¬(p:ℤ)∣e2 B) (hu : ¬(p:ℤ)∣u) : ¬(p:ℤ)∣e2 (u • B+(p:ℤ) • E) := by
  rw [e2_expansion,dvd_add_left (dvd_mul_right _ _)]
  intro h
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h with hut | hBt
  · exact hu ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hut)
  · exact hB hBt

theorem simple_root_obstruction {p : ℕ} (hp : p.Prime) (T B E : M) (q u : ℤ)
    (hq : q≠0) (hu : ¬(p:ℤ)∣u) (hB : ¬(p:ℤ)∣(T*B).trace) :
    (T*(1+q • (u • B+(p:ℤ) • E))).trace ≠ T.trace := by
  simp only [mul_add,mul_one,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul]
  simp only [zsmul_eq_mul,Int.cast_id]
  intro h
  have hex : q*(u*(T*B).trace+(p:ℤ)*(T*E).trace)=0 := by omega
  have hx := (mul_eq_zero.mp hex).resolve_left hq
  have hd : (p:ℤ)∣u*(T*B).trace := by exact ⟨-(T*E).trace,by rw [mul_neg]; linarith⟩
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hd).elim hu hB

theorem zero_root_obstruction {p : ℕ} (hp : p.Prime) (B E : M) (q u : ℤ)
    (hq : q≠0) (hd : (p:ℤ)∣q) (hu : ¬(p:ℤ)∣u) (hB : ¬(p:ℤ)∣e2 B)
    (hdet : (1+q • (u • B+(p:ℤ) • E)).det=1) :
    (1+q • (u • B+(p:ℤ) • E)).trace ≠ 3 := by
  let C := u • B+(p:ℤ) • E
  change (1+q • C).det=1 at hdet
  change (1+q • C).trace≠3
  rw [Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one]
  simp only [Fintype.card_fin,Nat.cast_ofNat,zsmul_eq_mul,Int.cast_id]
  intro he
  have hz : q*C.trace=0 := by omega
  have ht := (mul_eq_zero.mp hz).resolve_left hq
  rw [determinant_expansion,ht] at hdet
  have hfac : q^2*(e2 C+q*C.det)=0 := by nlinarith only [hdet]
  have hc := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hq)
  apply e2_nonzero_mod hp B E u hB hu
  obtain ⟨w,hw⟩ := hd
  change (p:ℤ)∣e2 C
  refine ⟨-(w*C.det),?_⟩
  rw [hw] at hc
  nlinarith only [hc]

#print axioms simple_root_obstruction
#print axioms zero_root_obstruction
end TraceClassification
