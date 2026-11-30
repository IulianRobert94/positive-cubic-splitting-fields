import QuadraticReal
import Signature
import DirichletUnits
open NumberField IntermediateField Polynomial
open scoped IntermediateField NumberField
noncomputable section
namespace CubicCollision

private theorem root_in_split {s : ℕ} {r : ℝ} (hr : r^3+(s:ℝ)*r+s=0) :
    (r:ℂ)∈splitField s := by
  apply IntermediateField.subset_adjoin
  change (r:ℂ)^3+(s:ℂ)*r+s=0
  exact_mod_cast hr

/-- Each of the two unique real roots generates the same cubic field in ℝ. -/
theorem equal_real_root_fields {s t : ℕ} (hs : 0<s) (ht : 0<t)
    (heq : splitField s=splitField t) {r q : ℝ}
    (hr : r^3+(s:ℝ)*r+s=0) (hq : q^3+(t:ℝ)*q+t=0) : ℚ⟮r⟯ = ℚ⟮q⟯ := by
  apply le_antisymm
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact re_mem_real_root_field ht hq (heq ▸ root_in_split hr)
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    exact re_mem_real_root_field hs hr (heq.symm ▸ root_in_split hq)

/-- The common real cubic field and its two integral generators, with their
real bounds. All hypotheses refer to the positive integral parameters and the
equality of the splitting fields inside the complex numbers. -/
theorem common_real_cubic {s t : ℕ} (hs : 0<s) (ht : 0<t)
    (heq : splitField s=splitField t) :
    ∃ (A : IntermediateField ℚ ℝ) (nf : NumberField A), letI := nf
      Module.finrank ℚ A=3 ∧ InfinitePlace.nrRealPlaces A=1 ∧
      ∃ x y : 𝓞 A, x^3+(s:𝓞 A)*x+s=0 ∧ y^3+(t:𝓞 A)*y+t=0 ∧
        (-1:ℝ)<A.val (x:A) ∧ A.val (x:A)<0 ∧ (-1:ℝ)<A.val (y:A) ∧ A.val (y:A)<0 := by
  obtain ⟨r,hr,-⟩ := unique_real_root s hs
  obtain ⟨q,hq,-⟩ := unique_real_root t ht
  let A : IntermediateField ℚ ℝ := ℚ⟮r⟯
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional (real_root_integral hr)
  let : NumberField A := NumberField.mk
  have hz : (q:ℂ)∈splitField t := by
    apply IntermediateField.subset_adjoin
    change (q:ℂ)^3+(t:ℂ)*q+t=0
    exact_mod_cast hq
  have hA : q∈A := re_mem_real_root_field hs hr (heq.symm ▸ hz)
  let x' : A := ⟨r,IntermediateField.mem_adjoin_simple_self ℚ r⟩
  let y' : A := ⟨q,hA⟩
  have xEq : x'^3+(s:A)*x'+s=0 := Subtype.ext hr
  have yEq : y'^3+(t:A)*y'+t=0 := Subtype.ext hq
  have integral (b : ℕ) (w : A) (hw : w^3+(b:A)*w+b=0) : IsIntegral ℤ w := by
    refine ⟨trinomial ℤ b,tri_monic ℤ b,?_⟩
    simpa [trinomial,add_assoc] using hw
  let x : 𝓞 A := ⟨x',integral s x' xEq⟩
  let y : 𝓞 A := ⟨y',integral t y' yEq⟩
  obtain ⟨hr1,hr2⟩ := bounds_of_root hs hr
  obtain ⟨hq1,hq2⟩ := bounds_of_root ht hq
  exact ⟨A,inferInstance,real_root_degree hs hr,root_field_one_real_place hs hr,x,y,
    Subtype.ext xEq,Subtype.ext yEq,hr1,hr2,hq1,hq2⟩

/-- Starting from a coincidence of the two splitting fields, the shifted
real roots are strictly positive coprime powers of one integral unit below 1. -/
theorem common_field_and_unit {s t : ℕ} (hs : 0<s) (ht : 0<t)
    (heq : splitField s=splitField t) :
    ∃ (A : IntermediateField ℚ ℝ) (nf : NumberField A), letI := nf
      Module.finrank ℚ A=3 ∧ InfinitePlace.nrRealPlaces A=1 ∧
      ∃ (x y : 𝓞 A) (hx : x^3+(s:𝓞 A)*x+s=0) (hy : y^3+(t:𝓞 A)*y+t=0)
        (δ : (𝓞 A)ˣ) (a b : ℕ), 0<A.val (δ:A) ∧ A.val (δ:A)<1 ∧
        0<a ∧ 0<b ∧ a.Coprime b ∧ CubicCollisions.unitOfRoot s x hx=δ^a ∧
        CubicCollisions.unitOfRoot t y hy=δ^b := by
  obtain ⟨A,nf,degree,places,x,y,hx,hy,-⟩ := common_real_cubic hs ht heq
  let := nf
  obtain ⟨δ,a,b,p1,p2,p3,p4,p5,p6,p7⟩ :=
    CubicCollisions.cubic_roots_common_generator A.val.toRingHom degree places s t hs ht x y hx hy
  exact ⟨A,nf,degree,places,x,y,hx,hy,δ,a,b,p1,p2,p3,p4,p5,p6,p7⟩

#print axioms equal_real_root_fields
#print axioms common_real_cubic
#print axioms common_field_and_unit
end CubicCollision
