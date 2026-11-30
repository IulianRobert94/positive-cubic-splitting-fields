import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Tactic

open NumberField
open scoped NumberField

namespace CubicCollisions

variable {K : Type*} [Field K]

private def emb (σ : K →+* ℝ) (u : (𝓞 K)ˣ) : ℝ := σ (u : K)

private theorem emb_injective (σ : K →+* ℝ) : Function.Injective (emb σ) :=
  σ.injective.comp (NumberField.Units.coe_injective K)

@[simp] private theorem emb_mul (σ : K →+* ℝ) (u v : (𝓞 K)ˣ) :
    emb σ (u*v)=emb σ u * emb σ v := by simp [emb]
@[simp] private theorem emb_zpow (σ : K →+* ℝ) (u : (𝓞 K)ˣ) (n : ℤ) :
    emb σ (u^n)=emb σ u ^ n := by simp [emb, NumberField.Units.coe_zpow]
@[simp] private theorem emb_pow (σ : K →+* ℝ) (u : (𝓞 K)ˣ) (n : ℕ) :
    emb σ (u^n)=emb σ u ^ n := by simp [emb]
@[simp] private theorem emb_neg_one (σ : K →+* ℝ) :
    emb σ (-1 : (𝓞 K)ˣ) = -1 := by simp [emb]
@[simp] private theorem emb_neg (σ : K →+* ℝ) (u : (𝓞 K)ˣ) :
    emb σ (-u) = -emb σ u := by
  change σ (- (u : K)) = -σ (u : K)
  exact map_neg σ _
@[simp] private theorem emb_inv (σ : K →+* ℝ) (u : (𝓞 K)ˣ) :
    emb σ u⁻¹ = (emb σ u)⁻¹ := by
  simpa using emb_zpow σ u (-1)
private theorem emb_ne_zero (σ : K →+* ℝ) (u : (𝓞 K)ˣ) : emb σ u ≠ 0 :=
  (map_ne_zero σ).mpr (NumberField.Units.coe_ne_zero u)

variable [NumberField K]

private theorem torsion_abs_one (σ : K →+* ℝ) (ζ : NumberField.Units.torsion K) :
    |emb σ ζ.1|=1 := by
  have h := (NumberField.Units.mem_torsion K).mp ζ.2
    (NumberField.InfinitePlace.mk (Complex.ofRealHom.comp σ))
  change ‖((σ (ζ.1 : K) : ℝ) : ℂ)‖=1 at h
  simpa [emb, Complex.norm_real, Real.norm_eq_abs] using h

private theorem abs_generator (σ : K →+* ℝ) (h : NumberField.Units.rank K=1) :
    ∃ G : (𝓞 K)ˣ, 0<emb σ G ∧
      ∀ U : (𝓞 K)ˣ, ∃ n : ℤ, |emb σ U|=emb σ G ^ n := by
  classical
  let o : Fin (NumberField.Units.rank K) := ⟨0,by omega⟩
  have : Unique (Fin (NumberField.Units.rank K)) := h ▸ inferInstanceAs (Unique (Fin 1))
  let E := NumberField.Units.fundSystem K o
  have hgen : ∀ U : (𝓞 K)ˣ, ∃ n : ℤ, |emb σ U|=|emb σ E| ^ n := by
    intro U
    obtain ⟨⟨ζ,e⟩,hf,-⟩ := NumberField.Units.exist_unique_eq_mul_prod K U
    have hprod : (∏ i, NumberField.Units.fundSystem K i ^ e i) = E^(e o) := by
      rw [Fintype.prod_unique, Subsingleton.elim default o]
    change U=ζ.1 * ∏ i, NumberField.Units.fundSystem K i ^ e i at hf
    refine ⟨e o,?_⟩
    rw [hf,hprod,emb_mul,abs_mul,torsion_abs_one,one_mul,emb_zpow,abs_zpow]
  have hn := emb_ne_zero σ E
  by_cases he : 0 < emb σ E
  · exact ⟨E,he, fun U => by simpa [abs_of_pos he] using hgen U⟩
  · have hneg : emb σ E<0 := lt_of_le_of_ne (le_of_not_gt he) hn
    refine ⟨-E, by simpa only [emb_neg,neg_pos] using hneg, ?_⟩
    intro U
    simpa only [emb_neg,abs_of_neg hneg] using hgen U

/-- In a cubic field with one real place, two positive integral units below one
are positive powers of a common positive integral unit below one. -/
theorem common_generator (σ : K →+* ℝ) (hc : Module.finrank ℚ K=3)
    (hr : NumberField.InfinitePlace.nrRealPlaces K=1) (U V : (𝓞 K)ˣ)
    (hu : 0 < σ (U : K)) (hu' : σ (U : K)<1)
    (hv : 0 < σ (V : K)) (hv' : σ (V : K)<1) :
    ∃ (δ : (𝓞 K)ˣ) (a b : ℕ), 0<σ (δ : K) ∧ σ (δ : K)<1 ∧
      0<a ∧ 0<b ∧ U=δ^a ∧ V=δ^b := by
  change 0<emb σ U at hu
  change emb σ U<1 at hu'
  change 0<emb σ V at hv
  change emb σ V<1 at hv'
  have hcount := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hplaces := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h : NumberField.Units.rank K=1 := by unfold NumberField.Units.rank; omega
  obtain ⟨G,hg,hgen⟩ := abs_generator σ h
  obtain ⟨a,ha⟩ := hgen U
  obtain ⟨b,hb⟩ := hgen V
  rw [abs_of_pos hu] at ha
  rw [abs_of_pos hv] at hb
  have solve (δ : (𝓞 K)ˣ) (D : 0<emb σ δ) (D' : emb σ δ<1) (A B : ℤ)
      (hA : emb σ U = emb σ δ ^ A) (hB : emb σ V = emb σ δ ^ B) :
      ∃ (δ : (𝓞 K)ˣ) (a b : ℕ), 0<σ (δ : K) ∧ σ (δ : K)<1 ∧
        0<a ∧ 0<b ∧ U=δ^a ∧ V=δ^b := by
    have hA' : 0<A := (zpow_lt_one_iff_right_of_lt_one₀ D D').mp (hA ▸ hu')
    have hB' : 0<B := (zpow_lt_one_iff_right_of_lt_one₀ D D').mp (hB ▸ hv')
    refine ⟨δ,A.toNat,B.toNat,D,D',by omega,by omega,emb_injective σ ?_,emb_injective σ ?_⟩
    · rw [emb_pow,← zpow_natCast,Int.toNat_of_nonneg (by omega),← hA]
    · rw [emb_pow,← zpow_natCast,Int.toNat_of_nonneg (by omega),← hB]
  rcases lt_trichotomy (emb σ G) 1 with hG|hG|hG
  · exact solve G hg hG a b ha hb
  · simp [hG] at ha
    linarith
  · apply solve G⁻¹ (by simpa using inv_pos.mpr hg) (by simpa using inv_lt_one_of_one_lt₀ hG) (-a) (-b)
    · simpa [inv_zpow] using ha
    · simpa [inv_zpow] using hb

/-- The shared base can be chosen so that the two positive exponents are coprime. -/
theorem common_generator_coprime (σ : K →+* ℝ) (hc : Module.finrank ℚ K=3)
    (hr : NumberField.InfinitePlace.nrRealPlaces K=1) (U V : (𝓞 K)ˣ)
    (hu : 0 < σ (U : K)) (hu' : σ (U : K)<1)
    (hv : 0 < σ (V : K)) (hv' : σ (V : K)<1) :
    ∃ (δ : (𝓞 K)ˣ) (a b : ℕ), 0<σ (δ : K) ∧ σ (δ : K)<1 ∧
      0<a ∧ 0<b ∧ a.Coprime b ∧ U=δ^a ∧ V=δ^b := by
  obtain ⟨G,A,B,hG,hG',hA,hB,hU,hV⟩ := common_generator σ hc hr U V hu hu' hv hv'
  let g := A.gcd B
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hA
  have hga : g ∣ A := Nat.gcd_dvd_left A B
  have hgb : g ∣ B := Nat.gcd_dvd_right A B
  refine ⟨G^g,A/g,B/g,?_,?_,Nat.div_pos (Nat.le_of_dvd hA hga) hg,
    Nat.div_pos (Nat.le_of_dvd hB hgb) hg,Nat.coprime_div_gcd_div_gcd hg,?_,?_⟩
  · change 0<emb σ (G^g)
    rw [emb_pow]
    exact pow_pos hG _
  · change emb σ (G^g)<1
    rw [emb_pow]
    exact pow_lt_one₀ hG.le hG' hg.ne'
  · rw [← pow_mul,Nat.mul_div_cancel' hga,← hU]
  · rw [← pow_mul,Nat.mul_div_cancel' hgb,← hV]

/-- The shift of an integral root of the trinomial is an algebraic-integer unit.
The inverse follows from the constant term of its shifted cubic. -/
def unitOfRoot (s x : 𝓞 K) (hx : x^3 + s*x+s=0) : (𝓞 K)ˣ where
  val := 1+x
  inv := x^2-x+(s+1)
  val_inv := by linear_combination hx
  inv_val := by linear_combination hx

private theorem shifted_root_bounds (s x : ℝ) (hs : 0<s) (hx : x^3+s*x+s=0) :
    0<1+x ∧ 1+x<1 := by
  constructor
  · by_contra! H
    have h1 : x<0 := by linarith
    have h2 : x^3<0 := by simpa only [Odd.pow_neg_iff (by decide : Odd 3)] using h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le H]
  · by_contra! H
    have h1 : 0≤x := by linarith
    nlinarith [pow_nonneg h1 3,mul_nonneg hs.le h1]

/-- The shared-generator statement applied directly to the positive-parameter trinomials. -/
theorem cubic_roots_common_generator (σ : K →+* ℝ) (hc : Module.finrank ℚ K=3)
    (hr : NumberField.InfinitePlace.nrRealPlaces K=1)
    (s t : ℕ) (hs : 0<s) (ht : 0<t) (x y : 𝓞 K)
    (hx : x^3+(s : 𝓞 K)*x+s=0) (hy : y^3+(t : 𝓞 K)*y+t=0) :
    ∃ (δ : (𝓞 K)ˣ) (a b : ℕ), 0<σ (δ : K) ∧ σ (δ : K)<1 ∧
      0<a ∧ 0<b ∧ a.Coprime b ∧ unitOfRoot s x hx=δ^a ∧ unitOfRoot t y hy=δ^b := by
  let f := σ.comp (algebraMap (𝓞 K) K)
  have bounds (d : ℕ) (hd : 0<d) (z : 𝓞 K) (hz : z^3+(d : 𝓞 K)*z+d=0) :
      0<σ (unitOfRoot d z hz : K) ∧ σ (unitOfRoot d z hz : K)<1 := by
    have hh : (f z)^3+(d:ℝ)*f z+d=0 := by simpa using congrArg f hz
    have hl := shifted_root_bounds d (f z) (by exact_mod_cast hd) hh
    change 0<f (1+z) ∧ f (1+z)<1
    simpa only [map_add,map_one] using hl
  exact common_generator_coprime σ hc hr _ _ (bounds s hs x hx).1 (bounds s hs x hx).2
    (bounds t ht y hy).1 (bounds t ht y hy).2

/-- At a mixed pair the larger-than-one unit has reciprocal a positive power
of a shared base in the interval (0,1). -/
theorem mixed_units_common_generator (σ : K →+* ℝ) (hc : Module.finrank ℚ K=3)
    (hr : NumberField.InfinitePlace.nrRealPlaces K=1) (U V : (𝓞 K)ˣ)
    (hu : 0 < σ (U : K)) (hu' : σ (U : K)<1) (hv : 1<σ (V : K)) :
    ∃ (δ : (𝓞 K)ˣ) (a b : ℕ), 0<σ (δ : K) ∧ σ (δ : K)<1 ∧
      0<a ∧ 0<b ∧ a.Coprime b ∧ U=δ^a ∧ V⁻¹=δ^b := by
  apply common_generator_coprime σ hc hr U V⁻¹ hu hu'
  · change 0<emb σ V⁻¹
    rw [emb_inv]
    exact inv_pos.mpr (zero_lt_one.trans hv)
  · change emb σ V⁻¹<1
    rw [emb_inv]
    exact inv_lt_one_of_one_lt₀ hv

omit [NumberField K] in
/-- Taking field norms preserves the geometric-sum divisibility. -/
theorem norm_one_sub_dvd (δ : (𝓞 K)ˣ) (a : ℕ) :
    Algebra.norm ℤ (1 - (δ : 𝓞 K)) ∣ Algebra.norm ℤ (1 - (δ : 𝓞 K)^a) :=
  map_dvd (Algebra.norm ℤ) (one_sub_dvd_one_sub_pow (δ : 𝓞 K) a)

#print axioms norm_one_sub_dvd
#print axioms mixed_units_common_generator
#print axioms cubic_roots_common_generator
#print axioms common_generator
#print axioms common_generator_coprime
end CubicCollisions
