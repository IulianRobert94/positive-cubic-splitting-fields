import SignedLift
import TraceIdentities
import Mathlib.Data.Int.ModEq

namespace TraceClassification

def mat (D : Mˣ) (k : ℤ) : M := (D^k:Mˣ)

theorem det_powers (D : Mˣ) (hdet : (D:M).det=1) (k : ℤ) : (mat D k).det=1 := by
  let f : Mˣ →* ℤˣ := Units.map Matrix.detMonoidHom
  have hD : f D=1 := Units.ext hdet
  change ((f (D^k):ℤˣ):ℤ)=1
  rw [map_zpow,hD,one_zpow];rfl

theorem decompose_power (D : Mˣ) (o : ℕ) (s j : ℤ) :
    mat D (s+o*j)=mat D s*((((D^o)^j):Mˣ):M) := by
  rw [mat,zpow_add,zpow_mul,zpow_natCast,Units.val_mul];rfl

/-- Matrix trace is periodic modulo p when D^o is the identity modulo p. -/
theorem periodic_mod {p o : ℕ} (hp : p.Prime) (ho : 2<p) (D : Mˣ) (B : M)
    (hper : ((D^o:Mˣ):M)=1+(p:ℤ) • B) (s j : ℤ) :
    (mat D s).trace ≡ (mat D (s+o*j)).trace [ZMOD (p:ℤ)] := by
  by_cases hj : j=0
  · simp [hj]
  obtain ⟨q,u,E,_,hd,_,he⟩ := PowerLifting.signed hp ho (D^o) B hper j hj
  apply Int.modEq_iff_dvd.mpr
  rw [decompose_power,he,mul_add,mul_one,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul]
  simp only [zsmul_eq_mul,Int.cast_id,add_sub_cancel_left]
  exact hd.trans (dvd_mul_right _ _)

/-- In a certified residue class there is no second root. The determinant handles the
zero class and the first trace derivative handles every other class. -/
theorem unique_in_class {p o : ℕ} (hp : p.Prime) (ho : 2<p) (D : Mˣ) (B : M)
    (hdet : (D:M).det=1) (hper : ((D^o:Mˣ):M)=1+(p:ℤ) • B)
    (he2 : ¬(p:ℤ)∣e2 B) (s j : ℤ) (hj : j≠0)
    (hs : (mat D s).trace=3) (hslope : s≠0 → ¬(p:ℤ)∣(mat D s*B).trace) :
    (mat D (s+o*j)).trace≠3 := by
  obtain ⟨q,u,E,hq,hd,hu,hE⟩ := PowerLifting.signed hp ho (D^o) B hper j hj
  by_cases h0 : s=0
  · subst s
    have hI : mat D 0=1 := by simp [mat]
    have H : mat D (0+o*j)=1+q • (u • B+(p:ℤ) • E) := by rw [decompose_power,hI,one_mul,hE]
    have det := det_powers D hdet (0+o*j)
    rw [H] at det ⊢
    exact zero_root_obstruction hp B E q u hq hd hu he2 det
  · rw [decompose_power,hE,← hs]
    exact simple_root_obstruction hp (mat D s) B E q u hq hu (hslope h0)

/-- A finite certificate characterizes *every integer exponent* for a determinant-one
matrix. Only the residues 0 ≤ r < o are required in the coverage check. -/
theorem complete {p o : ℕ} (hp : p.Prime) (hodd : 2<p) (hpos : 0<o) (D : Mˣ)
    (B : M) (S : Finset ℤ) (hdet : (D:M).det=1)
    (hper : ((D^o:Mˣ):M)=1+(p:ℤ) • B) (he2 : ¬(p:ℤ)∣e2 B)
    (hval : ∀ s∈S, (mat D s).trace=3)
    (hslope : ∀ s∈S, s≠0 → ¬(p:ℤ)∣(mat D s*B).trace)
    (hcover : ∀ i : Fin o, (mat D (i.val:ℤ)).trace ≡ 3 [ZMOD (p:ℤ)] →
       ∃ s∈S, s ≡ i.val [ZMOD (o:ℤ)])
    (k : ℤ) : (mat D k).trace=3 ↔ k∈S := by
  refine ⟨?_,hval k⟩
  intro hk
  have hoZ : 0<(o:ℤ) := by exact_mod_cast hpos
  let r := k%(o:ℤ)
  have hr : 0≤r := Int.emod_nonneg _ hoZ.ne'
  have hlt : r<(o:ℤ) := Int.emod_lt_of_pos _ hoZ
  let i : Fin o := ⟨r.toNat,by omega⟩
  have hi : (i.val:ℤ)=r := Int.toNat_of_nonneg hr
  have hre : r+(o:ℤ)*(k/(o:ℤ))=k := Int.emod_add_mul_ediv k o
  have hm := periodic_mod hp hodd D B hper r (k/(o:ℤ))
  rw [hre,hk] at hm
  obtain ⟨s,hs,hsi⟩ := hcover i (by simpa only [hi] using hm)
  rw [hi] at hsi
  have hrmod : r ≡ k [ZMOD (o:ℤ)] := by change (k%o)%o=k%o;rw [Int.emod_emod]
  obtain ⟨j,hj⟩ := (hsi.trans hrmod).dvd
  have hjk : s+(o:ℤ)*j=k := by omega
  by_cases hzero : j=0
  · rw [hzero,mul_zero,add_zero] at hjk
    simpa only [←hjk] using hs
  · have h := unique_in_class hp hodd D B hdet hper he2 s j hzero (hval s hs) (hslope s hs)
    exact False.elim (h (hjk ▸ hk))

#print axioms complete
end TraceClassification
