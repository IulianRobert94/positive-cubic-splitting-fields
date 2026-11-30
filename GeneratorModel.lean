import Archimedean
import ConjugateCoordinates
import SharedPowers

namespace CubicCertificate

/-- The conjugates of a common generator of the two positive units. -/
structure GeneratorModel (s t : ℕ) where
  T : ℤ
  h : ℕ
  r : ℝ
  z : ℂ
  A : ℕ
  B : ℕ
  rpos : 0 < r
  rlt : r < 1
  nonreal : z.im ≠ 0
  hpos : 0 < h
  hdvdS : h ∣ s
  hdvdT : h ∣ t
  Apos : 0 < A
  Bpos : 0 < B
  cop : A.Coprime B
  sum : (r:ℂ)+z+star z=(T:ℂ)
  pairs : (r:ℂ)*z+(r:ℂ)*star z+z*star z=(T:ℂ)+(h:ℂ)
  prod : (r:ℂ)*z*star z=1
  sumA : (r:ℂ)^A+z^A+(star z)^A=3
  pairA : (r:ℂ)^A*z^A+(r:ℂ)^A*(star z)^A+z^A*(star z)^A=3+(s:ℂ)
  sumB : (r:ℂ)^B+z^B+(star z)^B=3
  pairB : (r:ℂ)^B*z^B+(r:ℂ)^B*(star z)^B+z^B*(star z)^B=3+(t:ℂ)

private theorem vieta_roots {x y z : ℂ} {T H : ℤ} (hs : x+y+z=(T:ℂ))
    (hl : x*y+x*z+y*z=(T:ℂ)+(H:ℂ)) (hp : x*y*z=1) :
    rootOf T H x ∧ rootOf T H y ∧ rootOf T H z := by
  unfold rootOf
  push_cast
  constructor
  · linear_combination x^2*hs - x*hl + hp
  constructor
  · linear_combination y^2*hs - y*hl + hp
  · linear_combination z^2*hs - z*hl + hp

private theorem invsum {x y z : ℂ} (h : x*y*z=1) :
    x⁻¹+y⁻¹+z⁻¹=x*y+x*z+y*z := by
  have hx : x≠0 := by intro e; simp [e] at h
  have hy : y≠0 := by intro e; simp [e] at h
  have hz : z≠0 := by intro e; simp [e] at h
  field_simp
  linear_combination -(x*y+x*z+y*z)*h

theorem GeneratorModel.integer_powers {s t : ℕ} (m : GeneratorModel s t) :
    tr m.T m.h (xp m.T m.h 0 m.A) = 3 ∧ tr m.T m.h (xp m.T m.h 0 m.B) = 3 ∧
    tr m.T m.h (xp m.T m.h 0 (-(m.A:ℤ)))-3 = s ∧
    tr m.T m.h (xp m.T m.h 0 (-(m.B:ℤ)))-3 = t := by
  have hp (k : ℕ) : (m.r:ℂ)^k*m.z^k*(star m.z)^k=1 := by
    rw [← mul_pow,← mul_pow,m.prod,one_pow]
  obtain ⟨hx,hy,hz⟩ := vieta_roots (H:=(m.h:ℤ)) m.sum (by exact_mod_cast m.pairs) m.prod
  have F:= trace_conjugates m.sum (h:=(m.h:ℤ)) (by exact_mod_cast m.pairs) hx hy hz
  constructor
  · have hh : (tr m.T m.h (xp m.T m.h 0 (m.A:ℤ)):ℂ) = 3 := by
      simpa only [zpow_natCast,m.sumA] using F (m.A:ℤ)
    exact_mod_cast hh
  constructor
  · have hh : (tr m.T m.h (xp m.T m.h 0 (m.B:ℤ)):ℂ) = 3 := by
      simpa only [zpow_natCast,m.sumB] using F (m.B:ℤ)
    exact_mod_cast hh
  constructor
  · have hh:=F (-(m.A:ℤ))
    simp only [zpow_neg,zpow_natCast,invsum (hp m.A),m.pairA] at hh
    exact_mod_cast (show (tr m.T m.h (xp m.T m.h 0 (-(m.A:ℤ))):ℂ)-3=(s:ℂ) by rw [hh]; ring)
  · have hh:=F (-(m.B:ℤ))
    simp only [zpow_neg,zpow_natCast,invsum (hp m.B),m.pairB] at hh
    exact_mod_cast (show (tr m.T m.h (xp m.T m.h 0 (-(m.B:ℤ))):ℂ)-3=(t:ℂ) by rw [hh]; ring)

theorem GeneratorModel.h_dvd_120 {s t : ℕ} (m : GeneratorModel s t)
    (hs : 0<s) (ht : 0<t) (hst : s≠t) : m.h ∣ 120 := by
  have prodPow (k : ℕ) : (m.r:ℂ)^k * m.z^k * (star m.z)^k=1 := by
    rw [← mul_pow,← mul_pow,m.prod,one_pow]
  let U : CubicTrace.UnitRoots s := ⟨_,_,_,m.sumA,m.pairA,prodPow _⟩
  let V : CubicTrace.UnitRoots t := ⟨_,_,_,m.sumB,m.pairB,prodPow _⟩
  have shared (x : ℂ) : (x^m.A)^m.B=(x^m.B)^m.A := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
  apply dvd_trans (Nat.dvd_gcd m.hdvdS m.hdvdT)
  exact CubicTrace.gcd_dvd_of_conjugate_powers U V hs ht m.Bpos m.Apos m.cop.symm hst
    (shared _) (shared _) (shared _)

theorem GeneratorModel.bounds_mem {s t : ℕ} (m : GeneratorModel s t)
    (hs : 0<s) (ht : 0<t) (hd : s≠t) : (m.T,m.h) ∈ bounds := by
  have hN : m.r*(m.z.re^2+m.z.im^2)=1 := by
    have hh:=congrArg Complex.re m.prod
    simp [Complex.mul_re,Complex.mul_im] at hh
    nlinarith
  have hT : (m.T:ℝ)=m.r+2*m.z.re := by
    have hh:=congrArg Complex.re m.sum
    simp at hh
    linarith
  have hS : (m.T:ℝ)+(m.h:ℝ)=2*m.r*m.z.re+m.z.re^2+m.z.im^2 := by
    have hh:=congrArg Complex.re m.pairs
    simp [Complex.mul_re] at hh
    nlinarith
  have hNorm : (m.h:ℝ)=(1-m.r)*((1-m.z.re)^2+m.z.im^2) := by
    nlinarith [hN,hT,hS]
  have hdiv:=m.h_dvd_120 hs ht hd
  have hle := Nat.le_of_dvd (by decide : 0<120) hdiv
  have hb := archimedean_bound m.rpos m.rlt hN (by rw [← hNorm]; exact_mod_cast hle)
  rw [←hT] at hb
  have ht1 : (-27:ℤ) < m.T := by exact_mod_cast hb.2.1
  have ht2 : m.T<27 := by exact_mod_cast hb.2.2
  obtain ⟨hDisc,hNeg⟩ := conjugate_tests m.rpos m.nonreal hT hS hN
  have hD : m.T*m.T*(m.T+m.h)*(m.T+m.h)-4*(m.T+m.h)^3-4*m.T^3-27+
    18*m.T*(m.T+m.h) < 0 := by
      have eq : m.T*m.T*(m.T+m.h)*(m.T+m.h) = m.T^2*(m.T+m.h)^2 := by ring
      rw [eq]
      exact_mod_cast hDisc
  have hNeg' : (-2:ℤ)-2*m.T-m.h≠0 := by
    have q : (-2:ℝ)-2*m.T-m.h≠0 := by intro h; apply hNeg; linarith
    exact_mod_cast q
  have hadm : admissible m.T m.h=true := by
    simpa [admissible] using And.intro hdiv (And.intro m.hpos (And.intro hNeg' hD))
  unfold bounds
  apply List.mem_flatMap.mpr
  let i := (m.T+27).toNat
  have he : (i:ℤ)-27=m.T := by dsimp [i]; omega
  have hir : i<55 := by dsimp [i]; omega
  refine ⟨(i:ℤ),?_,?_⟩
  · change (i:ℤ) ∈ (List.range 55).flatMap (fun a : ℕ => [(a:ℤ)])
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hir,by simp⟩
  apply List.mem_filterMap.mpr
  rw [he]
  refine ⟨m.h,?_,by simp [hadm]⟩
  apply List.mem_map.mpr
  refine ⟨m.h-1,List.mem_range.mpr (by have := m.hpos; omega),by have := m.hpos; omega⟩

#print axioms GeneratorModel.bounds_mem
#print axioms GeneratorModel.integer_powers
#print axioms GeneratorModel.h_dvd_120
end CubicCertificate
