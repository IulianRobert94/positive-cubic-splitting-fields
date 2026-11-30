import Complete
import TraceCheckBridge
import CoordinateRing
import ExactChecker

namespace CubicCertificate
open TraceClassification

theorem matrix_zpow (t h k : ℤ) : asMat t h (xp t h 0 k)=mat (matrixUnit t h) k := by
  cases k with
  | ofNat n => simpa only [mat,Int.ofNat_eq_natCast,zpow_natCast,Units.val_pow_eq_pow_val] using coordinates_nat t h n
  | negSucc n => simpa only [mat,zpow_negSucc,←inv_pow,Units.val_pow_eq_pow_val] using coordinates_neg t h n

theorem matrix_trace_zpow (t h k : ℤ) : (mat (matrixUnit t h) k).trace=tr t h (xp t h 0 k) :=
  by rw [←matrix_zpow,mat_trace]

private theorem det_unit (t h : ℤ) : (matrixUnit t h : Mat).det=1 := by
  change (asMat t h (0,1,0)).det=1
  simp [Matrix.det_fin_three,asMat]

private theorem mat_affine (t h p x y z : ℤ) :
    asMat t h (1+p*x,p*y,p*z)=1+p • asMat t h (x,y,z) := by
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [asMat] <;> ring

private theorem orbit_hits (t h p : ℤ) (L : List ℤ) (o i n j : ℕ) (a : Coeff)
    (hv : checkExactOrbit t h p L o i a n=true) (hlt : j<n)
    (hm : (tr t h ((step t h 0)^[j] a)-3)%p=0) : ∃s∈L, s%(o:ℤ)=(i+j:ℕ) := by
  induction n generalizing i j a with
  | zero => omega
  | succ n ih =>
    obtain ⟨cur,tail⟩ := Bool.and_eq_true_iff.mp hv
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply] at hm
      have hyes : L.any (fun k => decide (k%(o:ℤ)=(i:ℤ)))=true := by
        have heq := beq_iff_eq.mp cur
        simpa only [hm,decide_true] using heq.symm
      obtain ⟨s,hs,h⟩ := List.any_eq_true.mp hyes
      exact ⟨s,hs,by simpa only [Nat.add_zero] using of_decide_eq_true h⟩
    | succ j =>
      rw [Function.iterate_succ_apply] at hm
      obtain ⟨s,hs,he⟩ := ih (i+1) j (step t h 0 a) tail (by omega) hm
      exact ⟨s,hs,by convert he using 1 <;> omega⟩

set_option maxHeartbeats 900000 in
theorem rowSound (r : Cert) (hr : exactValid r=true) (k : ℤ) :
    tr r.t r.h (xp r.t r.h 0 k)=3 ↔ k∈r.roots := by
  let a := xp r.t r.h 0 r.period
  let q := (r.p:ℤ)
  let d : Coeff := ((a.1-1)/q,a.2.1/q,a.2.2/q)
  let D := matrixUnit r.t r.h
  let B := asMat r.t r.h d
  simp only [exactValid,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hr
  obtain ⟨hp,hp3,ho,_,hvals,ha1,ha2,ha3,he2,hslopes,horbit⟩ := hr
  change (a.1-1)%q=0 at ha1
  change a.2.1%q=0 at ha2
  change a.2.2%q=0 at ha3
  change ((tr r.t r.h d)^2-tr r.t r.h (mult r.t r.h 0 d d))%q≠0 at he2
  have hx : a.1=1+q*d.1 := by
    have hh := Int.emod_add_mul_ediv (a.1-1) q
    change a.1=1+q*((a.1-1)/q)
    omega
  have hy : a.2.1=q*d.2.1 := by
    have hh := Int.emod_add_mul_ediv a.2.1 q
    change a.2.1=q*(a.2.1/q)
    omega
  have hz : a.2.2=q*d.2.2 := by
    have hh := Int.emod_add_mul_ediv a.2.2 q
    change a.2.2=q*(a.2.2/q)
    omega
  have hac : a=(1+q*d.1,q*d.2.1,q*d.2.2) := Prod.ext hx (Prod.ext hy hz)
  have hperiod : ((D^r.period : Matˣ):Mat)=1+(r.p:ℤ) • B := by
    rw [Units.val_pow_eq_pow_val,←coordinates_nat]
    change asMat r.t r.h a=1+q • asMat r.t r.h d
    rw [hac,mat_affine]
  have hB : ¬(r.p:ℤ)∣e2 B := by
    intro hd
    apply he2
    apply Int.emod_eq_zero_of_dvd
    have H := hd.mul_left 2
    rw [twice_e2] at H
    simpa only [B,←mat_mult,mat_trace] using H
  have hval : ∀s∈r.roots.toFinset, (mat D s).trace=3 := by
    intro s hs
    rw [matrix_trace_zpow]
    exact of_decide_eq_true (List.all_eq_true.mp hvals s (List.mem_toFinset.mp hs))
  have hsl : ∀s∈r.roots.toFinset, s≠0 → ¬(r.p:ℤ)∣(mat D s*B).trace := by
    intro s hs hne hbad
    have h := of_decide_eq_true (List.all_eq_true.mp hslopes s (List.mem_toFinset.mp hs))
    have hh := h.resolve_left hne
    apply hh
    apply Int.emod_eq_zero_of_dvd
    simpa only [B,D,←matrix_zpow,←mat_mult,mat_trace] using hbad
  have cover : ∀i : Fin r.period, (mat D (i.val:ℤ)).trace ≡ 3 [ZMOD (r.p:ℤ)] →
        ∃s∈r.roots.toFinset, s ≡ i.val [ZMOD (r.period:ℤ)] := by
    intro i hmod
    rw [matrix_trace_zpow] at hmod
    have hh := Int.emod_eq_zero_of_dvd hmod.symm.dvd
    simp only [xp,Int.natCast_nonneg,↓reduceIte,Int.natAbs_natCast] at hh
    obtain ⟨s,hs,he⟩ := orbit_hits _ _ _ _ _ 0 _ i.val _ horbit i.isLt hh
    refine ⟨s,List.mem_toFinset.mpr hs,?_⟩
    change s%(r.period:ℤ)=(i.val:ℤ)%(r.period:ℤ)
    rw [Int.emod_eq_of_lt (show 0≤(i.val:ℤ) by omega) (show (i.val:ℤ)<(r.period:ℤ) by exact_mod_cast i.isLt)]
    simpa only [Nat.zero_add] using he
  have H := TraceClassification.complete hp (by omega) ho D B r.roots.toFinset
    (det_unit r.t r.h) hperiod hB hval hsl cover k
  simpa only [matrix_trace_zpow,List.mem_toFinset,D] using H

#print axioms rowSound
end CubicCertificate
