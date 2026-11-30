import RealCubic

open NumberField IntermediateField Polynomial
open scoped IntermediateField NumberField
noncomputable section
namespace CubicCollision

theorem real_root_aeval {s : ℕ} {r : ℝ} (hr : r^3+(s:ℝ)*r+s=0) :
    aeval r (trinomial ℚ s)=0 := by simpa [trinomial,add_assoc] using hr

theorem real_root_integral {s : ℕ} {r : ℝ} (hr : r^3+(s:ℝ)*r+s=0) :
    IsIntegral ℚ r := ⟨trinomial ℚ s,tri_monic ℚ s,real_root_aeval hr⟩

theorem real_root_degree {s : ℕ} (hs : 0<s) {r : ℝ} (hr : r^3+(s:ℝ)*r+s=0) :
    Module.finrank ℚ ℚ⟮r⟯ =3 := by
  rw [IntermediateField.adjoin.finrank (real_root_integral hr),
    ←minpoly.eq_of_irreducible_of_monic (tri_irred s hs) (real_root_aeval hr) (tri_monic ℚ s),
    tri_degree]

theorem root_field_one_real_place {s : ℕ} (hs : 0<s) {r : ℝ} (hr : r^3+(s:ℝ)*r+s=0)
    [NumberField ℚ⟮r⟯] : InfinitePlace.nrRealPlaces ℚ⟮r⟯=1 := by
  classical
  let A : IntermediateField ℚ ℝ := ℚ⟮r⟯
  let x : A := ⟨r,IntermediateField.mem_adjoin_simple_self ℚ r⟩
  have hx : x^3+(s:A)*x+s=0 := Subtype.ext hr
  have hincl (f : A →+* ℝ) : f = A.val.toRingHom := by
    have he : f.toRatAlgHom = A.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      intro y hy
      have hyr : y = r := hy
      subst y
      change f x = r
      apply (unique_real_root s hs).unique _ hr
      simpa using congrArg f hx
    exact congrArg AlgHom.toRingHom he
  have : Subsingleton {φ : A →+* ℂ // ComplexEmbedding.IsReal φ} := by
    constructor
    intro f g
    apply Subtype.ext
    ext z
    rw [← f.2.coe_embedding_apply,← g.2.coe_embedding_apply,hincl f.2.embedding,
      hincl g.2.embedding]
  have hu : InfinitePlace.nrRealPlaces A ≤ 1 := by
    rw [← InfinitePlace.card_real_embeddings]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hd := real_root_degree hs hr
  have hl := InfinitePlace.nrRealPlaces_pos_of_odd_finrank
    (K:=A) (by rw [show Module.finrank ℚ A=3 from hd]; decide)
  change InfinitePlace.nrRealPlaces A=1
  omega

end CubicCollision
