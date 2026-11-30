import Pair
import Mathlib

open NumberField Polynomial IntermediateField
open scoped Polynomial IntermediateField
noncomputable section

namespace CubicCollision

def trinomial (R : Type*) [CommRing R] (s : ℕ) : R[X] :=
  X^3+(C (s:R)*X+C (s:R))

private lemma tri_small (R : Type*) [CommRing R] [Nontrivial R] (s : ℕ) :
    (C (s:R)*X+C (s:R)).degree < 3 := by
  compute_degree; norm_num

theorem tri_monic (R : Type*) [CommRing R] [Nontrivial R] (s : ℕ) :
    (trinomial R s).Monic := monic_X_pow_add (tri_small R s)

theorem tri_degree (R : Type*) [CommRing R] [Nontrivial R] (s : ℕ) :
    (trinomial R s).natDegree=3 := by
  unfold trinomial
  compute_degree <;> norm_num

theorem unique_real_root (s : ℕ) (hs : 0<s) :
    ∃! r : ℝ, r^3+(s:ℝ)*r+s=0 := by
  let f (r : ℝ) := r^3+(s:ℝ)*r+s
  have hc : Continuous f := by fun_prop
  have hm : StrictMono f := by
    intro a b h
    change a^3+(s:ℝ)*a+s<b^3+(s:ℝ)*b+s
    have h3 := (Odd.strictMono_pow (R:=ℝ) (by decide : Odd 3)) h
    nlinarith [mul_pos (show (0:ℝ)<s by exact_mod_cast hs) (sub_pos.mpr h)]
  have hz : (0:ℝ) ∈ Set.Icc (f (-1)) (f 0) := by
    constructor
    · change (-1:ℝ)^3+s*(-1)+s ≤ 0; linarith
    · change (0:ℝ) ≤ 0^3+s*0+s; positivity
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ)≤0) hc.continuousOn hz
  exact ⟨r,hr,fun x hx => hm.injective (hx.trans hr.symm)⟩

theorem bounds_of_root {s : ℕ} (hs : 0<s) {r : ℝ}
    (hr : r^3+(s:ℝ)*r+s=0) : -1<r ∧ r<0 := by
  have hsp : 0<(s:ℝ) := by exact_mod_cast hs
  constructor
  · by_contra! hh
    have hn : r<0 := by linarith
    have h3 : r^3<0 := (Odd.pow_neg_iff (by decide : Odd 3)).mpr hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hsp.le (show r+1≤0 by linarith)]
  · by_contra! hh
    nlinarith [pow_nonneg hh 3,mul_nonneg hsp.le hh]

theorem tri_irred (s : ℕ) (hs : 0<s) : Irreducible (trinomial ℚ s) := by
  have hi : Irreducible (trinomial ℤ s) := by
    apply ((tri_monic ℤ s).irreducible_iff_roots_eq_zero_of_degree_le_three
      (by rw [tri_degree]; decide) (by rw [tri_degree])).mpr
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro z hz
    have hroot := (Polynomial.mem_roots (tri_monic ℤ s).ne_zero).mp hz
    change (trinomial ℤ s).eval z=0 at hroot
    have eqn : z^3+(s:ℤ)*z+s=0 := by simpa [trinomial,add_assoc] using hroot
    have eqr : (z:ℝ)^3+(s:ℝ)*z+s=0 := by exact_mod_cast eqn
    have ⟨h1,h2⟩ := bounds_of_root hs eqr
    have h1' : (-1:ℤ)<z := by exact_mod_cast h1
    have h2' : z<0 := by exact_mod_cast h2
    omega
  have hm := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (tri_monic ℤ s).isPrimitive).mp hi
  simpa [trinomial] using hm

end CubicCollision
