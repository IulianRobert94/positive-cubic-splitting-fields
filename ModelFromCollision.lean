import EmbeddingData
import GeneratorModel

open NumberField IntermediateField Polynomial
open scoped IntermediateField NumberField ComplexConjugate
noncomputable section
namespace CubicCollision

private theorem mul_star_complex (z : ℂ) : z*star z=(Complex.normSq z:ℂ) := Complex.mul_conj z

private theorem one_sub_norm {A : IntermediateField ℚ ℝ} [NumberField A] (f : Frame A)
    (x : 𝓞 A) :
    ((Algebra.norm ℤ (1-x):ℤ):ℝ)=(1-A.val (x:A))*Complex.normSq (1-f.σ (x:A)) := by
  have h:=f.normInt (1-x)
  change ((Algebra.norm ℤ (1-x):ℤ):ℂ) = realEmb A ((1:𝓞 A)-x : 𝓞 A) * _ * _ at h
  simp only [map_sub,map_one] at h
  rw [mul_assoc,mul_star_complex] at h
  change ((Algebra.norm ℤ (1-x)):ℂ)=(1-((A.val (x:A):ℝ):ℂ))*(Complex.normSq (1-f.σ (x:A)):ℂ) at h
  exact_mod_cast h

private theorem frame_power {A : IntermediateField ℚ ℝ} [NumberField A] (f : Frame A)
    (deg : Module.finrank ℚ A=3) {s j : ℕ} (hs : 0<s) (x : 𝓞 A) (eqn : x^3+(s:𝓞 A)*x+s=0)
    (δ : (𝓞 A)ˣ) (hp : CubicCollisions.unitOfRoot s x eqn = δ^j) :
    ((realEmb A (δ:A))^j+(f.σ (δ:A))^j+(star (f.σ (δ:A)))^j=3) ∧
    ((realEmb A (δ:A))^j*(f.σ (δ:A))^j+(realEmb A (δ:A))^j*(star (f.σ (δ:A)))^j+
      (f.σ (δ:A))^j*(star (f.σ (δ:A)))^j=3+(s:ℂ)) ∧
    (Algebra.norm ℤ (1-(δ:𝓞 A)) ∣ (s:ℤ)) ∧ (f.σ (δ:A)).im ≠ 0 := by
  have e : x.val^3+(s:A)*x.val+s=0 := by simpa using congrArg (algebraMap (𝓞 A) A) eqn
  have hh:=f.shifted_root deg hs e
  have hO : (1:𝓞 A)+x=(δ:𝓞 A)^j := congrArg Units.val hp
  have hK : (1:A)+(x:A)=(δ:A)^j := congrArg Subtype.val hO
  have hh1 :=hh.1
  have hh2 :=hh.2.1
  rw [hK] at hh1 hh2
  simp only [map_pow,star_pow] at hh1 hh2
  refine ⟨hh1,hh2,?_,?_⟩
  · have val : Algebra.norm ℤ (-x)=(s:ℤ) := by
      have h := (f.normInt (-x)).trans hh.2.2
      exact_mod_cast h
    have hneg : 1-(δ:𝓞 A)^j = -x := by rw [←hO]; ring
    have q:=CubicCollisions.norm_one_sub_dvd δ j
    rwa [hneg,val] at q
  · intro h0
    have hxinj:= root_separates deg hs e
    have same : f.σ (δ:A)=otherEmb f.σ (δ:A) := (Complex.conj_eq_iff_im.mpr h0).symm
    have ht : f.σ (1+(x:A))=otherEmb f.σ (1+(x:A)) := by
      rw [hK,map_pow,map_pow,same]
    simp only [map_add,map_one,add_right_inj] at ht
    exact f.bc (hxinj ht)

theorem generator_model_of_splitField_eq {s t : ℕ} (hs : 0<s) (ht : 0<t)
    (heq : splitField s=splitField t) : Nonempty (CubicCertificate.GeneratorModel s t) := by
  obtain ⟨A,nf,deg,_,x,y,hx,hy,δ,a,b,hr,hr',ha,hb,hcop,hU,hV⟩ :=
    common_field_and_unit hs ht heq
  let := nf
  obtain ⟨f⟩ := exists_frame deg hs (x:=(x:A)) (by simpa using congrArg (algebraMap (𝓞 A) A) hx)
  obtain ⟨sumA,pairA,dvdA,hn⟩:=frame_power f deg hs x hx δ hU
  obtain ⟨sumB,pairB,dvdB,_⟩:=frame_power f deg ht y hy δ hV
  let r := A.val (δ:A)
  let z := f.σ (δ:A)
  let H : ℤ := Algebra.norm ℤ (1-(δ:𝓞 A))
  let T : ℤ := Algebra.trace ℤ (𝓞 A) (δ:𝓞 A)
  have realH : (H:ℝ)=(1-r)*Complex.normSq (1-z) := one_sub_norm f (δ:𝓞 A)
  have zne : 1-z ≠ 0 := by
    intro e
    have zez : z=1 := (sub_eq_zero.mp e).symm
    exact hn (by change z.im=0; rw [zez]; rfl)
  have hpos : 0<H := by
    exact_mod_cast (show (0:ℝ)<(H:ℝ) by rw [realH]; exact mul_pos (sub_pos.mpr hr') (Complex.normSq_pos.mpr zne))
  let h:=H.toNat
  have he : (h:ℤ)=H := Int.toNat_of_nonneg hpos.le
  have hdvdA : h ∣ s := by exact_mod_cast (show (h:ℤ)∣(s:ℤ) by rw [he]; exact dvdA)
  have hdvdB : h ∣ t := by exact_mod_cast (show (h:ℤ)∣(t:ℤ) by rw [he]; exact dvdB)
  have hsum : (r:ℂ)+z+star z=(T:ℂ) := (f.traceInt (δ:𝓞 A)).symm
  have hnorm : ((Algebra.norm ℤ (δ:𝓞 A)):ℂ)=(r:ℂ)*z*star z := f.normInt (δ:𝓞 A)
  have hp : (r:ℂ)*z*star z=1 := by
    have hu:=Int.isUnit_eq_one_or (δ.isUnit.map (Algebra.norm ℤ))
    rcases hu with pos|neg
    · simpa [pos] using hnorm.symm
    · rw [neg,mul_assoc,mul_star_complex] at hnorm
      have ep : (-1:ℝ)=r*Complex.normSq z := by exact_mod_cast hnorm
      linarith [mul_nonneg hr.le (Complex.normSq_nonneg z)]
  have hHC : (H:ℂ)=(1-(r:ℂ))*(1-z)*(1-star z) := by
    have q:=f.normInt (1-(δ:𝓞 A))
    change ((Algebra.norm ℤ (1-(δ:𝓞 A))):ℂ) = (1-realEmb A (δ:A))*(1-f.σ (δ:A))*(1-star (f.σ (δ:A)))
    simpa only [map_sub,map_one,star_sub,star_one] using q
  have hHC' : (h:ℂ)=(H:ℂ) := by exact_mod_cast he
  refine ⟨⟨T,h,r,z,a,b,hr,hr',hn,by omega,hdvdA,hdvdB,ha,hb,hcop,hsum,?_,hp,
      sumA,pairA,sumB,pairB⟩⟩
  rw [hHC']
  linear_combination hsum-hHC+hp

#print axioms generator_model_of_splitField_eq
end CubicCollision
