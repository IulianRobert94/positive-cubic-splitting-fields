import CommonField

open NumberField IntermediateField Polynomial
open scoped IntermediateField NumberField ComplexConjugate
noncomputable section
namespace CubicCollision

abbrev realEmb (A : IntermediateField ℚ ℝ) : A →ₐ[ℚ] ℂ :=
  (Complex.ofRealHom.comp A.val.toRingHom).toRatAlgHom

abbrev otherEmb {A : IntermediateField ℚ ℝ} (σ : A →ₐ[ℚ] ℂ) : A →ₐ[ℚ] ℂ :=
  ((starRingEnd ℂ).comp σ.toRingHom).toRatAlgHom

theorem root_separates {K : Type*} [Field K] [NumberField K]
    (deg : Module.finrank ℚ K=3) {s : ℕ} (hs : 0<s) {x : K}
    (eqn : x^3+(s:K)*x+s=0) : Function.Injective (fun φ : K →ₐ[ℚ] ℂ => φ x) := by
  apply (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) x).mp
  apply (Field.primitive_element_iff_minpoly_natDegree_eq ℚ x).mpr
  have hh : aeval x (trinomial ℚ s)=0 := by simpa [trinomial,add_assoc] using eqn
  rw [← minpoly.eq_of_irreducible_of_monic (tri_irred s hs) hh (tri_monic ℚ s),tri_degree,deg]

open Classical in
structure Frame (A : IntermediateField ℚ ℝ) [NumberField A] where
  σ : A →ₐ[ℚ] ℂ
  ab : realEmb A ≠ σ
  ac : realEmb A ≠ otherEmb σ
  bc : σ ≠ otherEmb σ
  cover : (Finset.univ : Finset (A →ₐ[ℚ] ℂ)) = {realEmb A,σ,otherEmb σ}

theorem exists_frame {A : IntermediateField ℚ ℝ} [NumberField A]
    (deg : Module.finrank ℚ A=3) {s : ℕ} (hs : 0<s) {x : A}
    (eqn : x^3+(s:A)*x+s=0) : Nonempty (Frame A) := by
  classical
  have card : Fintype.card (A →ₐ[ℚ] ℂ)=3 :=
    (AlgHom.card_of_splits ℚ A ℂ (fun _ => IsAlgClosed.splits _)).trans deg
  obtain ⟨σ,hσ⟩ := Fintype.exists_ne_of_one_lt_card (α:=A →ₐ[ℚ] ℂ) (by omega) (realEmb A)
  have hinj := root_separates deg hs eqn
  have hn : (σ x).im≠0 := by
    intro hi
    have he : ((σ x).re:ℂ) = σ x := Complex.ext (by simp) (by simpa using hi.symm)
    have hp : (σ x)^3+(s:ℂ)*σ x+s=0 := by simpa using congrArg σ eqn
    rw [← he] at hp
    have heq : (σ x).re ^3+(s:ℝ)*(σ x).re+s=0 := by exact_mod_cast hp
    have he' : (σ x).re=(x:ℝ) := (unique_real_root s hs).unique heq (by simpa using congrArg A.val eqn)
    exact hσ (hinj (show σ x=realEmb A x from he.symm.trans (congrArg Complex.ofReal he')))
  have hac : realEmb A ≠ otherEmb σ := by
    intro h
    have hh := congrArg Complex.im (DFunLike.congr_fun h x)
    change (((x:ℝ):ℂ)).im = -(σ x).im at hh
    exact hn (by simpa using hh)
  have hbc : σ ≠ otherEmb σ := by
    intro h
    have hh:=congrArg Complex.im (DFunLike.congr_fun h x)
    change (σ x).im = -(σ x).im at hh
    exact hn (by linarith)
  refine ⟨⟨σ,hσ.symm,hac,hbc,?_⟩⟩
  symm
  apply Finset.eq_univ_of_card
  simp [card,hσ.symm,hac,hbc]

theorem Frame.traceInt {A : IntermediateField ℚ ℝ} [NumberField A] (f : Frame A) (x : 𝓞 A) :
    (Algebra.trace ℤ (𝓞 A) x : ℂ)=realEmb A (x:A)+f.σ (x:A)+star (f.σ (x:A)) := by
  classical
  have hz := trace_eq_sum_embeddings ℂ (K:=ℚ) (x:=(x:A))
  rw [←Algebra.coe_trace_int x,f.cover] at hz
  rw [Finset.sum_insert (by simp [f.ab,f.ac]),Finset.sum_insert (by simp [f.bc]),Finset.sum_singleton] at hz
  simpa [add_assoc] using hz

theorem Frame.normInt {A : IntermediateField ℚ ℝ} [NumberField A] (f : Frame A) (x : 𝓞 A) :
    (Algebra.norm ℤ x : ℂ)=realEmb A (x:A)*f.σ (x:A)*star (f.σ (x:A)) := by
  classical
  have hz := Algebra.norm_eq_prod_embeddings ℚ ℂ (x:A)
  rw [←Algebra.coe_norm_int x,f.cover] at hz
  rw [Finset.prod_insert (by simp [f.ab,f.ac]),Finset.prod_insert (by simp [f.bc]),Finset.prod_singleton] at hz
  simpa [mul_assoc] using hz

private theorem vieta_tri (s x y z : ℂ) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : x^3+s*x+s=0) (hy : y^3+s*y+s=0) (hz : z^3+s*z+s=0) :
    (1+x)+(1+y)+(1+z)=3 ∧
    (1+x)*(1+y)+(1+x)*(1+z)+(1+y)*(1+z)=3+s ∧ (-x)*(-y)*(-z)=s := by
  have hh (a b : ℂ) (hab : a≠b) (ha : a^3+s*a+s=0) (hb : b^3+s*b+s=0) : a^2+a*b+b^2+s=0 := by
    apply (mul_eq_zero.mp (show (a-b)*(a^2+a*b+b^2+s)=0 by linear_combination ha-hb)).resolve_left (sub_ne_zero.mpr hab)
  have h₁ := hh x y hxy hx hy
  have h₂ := hh x z hxz hx hz
  have su : x+y+z=0 := (mul_eq_zero.mp (show (y-z)*(x+y+z)=0 by linear_combination h₁-h₂)).resolve_left (sub_ne_zero.mpr hyz)
  have pa : x*y+x*z+y*z=s := by linear_combination (x+y)*su-h₁
  exact ⟨by linear_combination su,by linear_combination 2*su+pa,
    by linear_combination -hx+x^2*su-x*pa⟩

theorem Frame.shifted_root {A : IntermediateField ℚ ℝ} [NumberField A] (f : Frame A)
    (deg : Module.finrank ℚ A=3) {s : ℕ} (hs : 0<s) {x : A} (eqn : x^3+(s:A)*x+s=0) :
    realEmb A (1+x)+f.σ (1+x)+star (f.σ (1+x))=3 ∧
    realEmb A (1+x)*f.σ (1+x)+realEmb A (1+x)*star (f.σ (1+x))+f.σ (1+x)*star (f.σ (1+x))=3+(s:ℂ) ∧
    realEmb A (-x)*f.σ (-x)*star (f.σ (-x))=(s:ℂ) := by
  have hinj:=root_separates deg hs eqn
  have hr (g : A →ₐ[ℚ] ℂ) : (g x)^3+(s:ℂ)*g x+s=0 := by simpa using congrArg g eqn
  have h:=vieta_tri (s:ℂ) _ _ _ (hinj.ne f.ab) (hinj.ne f.ac) (hinj.ne f.bc)
    (hr (realEmb A)) (hr f.σ) (hr (otherEmb f.σ))
  change (1+realEmb A x)+(1+f.σ x)+(1+star (f.σ x))=3 ∧ _ at h
  simpa [otherEmb] using h

end CubicCollision
