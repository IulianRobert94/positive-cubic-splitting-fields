import Pair
open scoped IntermediateField
open IntermediateField
noncomputable section
namespace CubicCollision

private lemma imag_product (A : IntermediateField ℚ ℝ) {B : ℝ} (hb : B≠0)
    (hb2 : B^2 ∈ A) {x y : ℝ} (hx : B*x∈A) (hy : B*y∈A) : x*y∈A := by
  have hh := A.div_mem (A.mul_mem hx hy) hb2
  convert hh using 1
  field_simp

/-- The quadratic extension consisting of a real part in A and an imaginary
part whose product with B is in A, where B² belongs to A. -/
private def quadraticReal (A : IntermediateField ℚ ℝ) (B : ℝ) (hb : B≠0)
    (hb2 : B^2∈A) : IntermediateField ℚ ℂ where
  carrier := {z | z.re∈A ∧ B*z.im∈A}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro z w ⟨hz,hi⟩ ⟨hw,hj⟩
    exact ⟨A.add_mem hz hw,by simpa only [Complex.add_im,mul_add] using A.add_mem hi hj⟩
  mul_mem' := by
    rintro z w ⟨hz,hi⟩ ⟨hw,hj⟩
    refine ⟨A.sub_mem (A.mul_mem hz hw) (imag_product A hb hb2 hi hj),?_⟩
    convert A.add_mem (A.mul_mem hz hj) (A.mul_mem hi hw) using 1
    rw [Complex.mul_im]; ring
  inv_mem' := by
    rintro z ⟨hz,hi⟩
    have hn : Complex.normSq z∈A :=
      A.add_mem (A.mul_mem hz hz) (imag_product A hb hb2 hi hi)
    refine ⟨?_,?_⟩
    · simpa [Complex.inv_re,div_eq_mul_inv] using A.mul_mem hz (A.inv_mem hn)
    · convert A.mul_mem (A.neg_mem hi) (A.inv_mem hn) using 1
      rw [Complex.inv_im]; ring
  algebraMap_mem' := by
    intro q
    change (q:ℂ).re∈A ∧ B*(q:ℂ).im∈A
    simp

/-- In the splitting field all real parts lie in the field of its real root. -/
theorem re_mem_real_root_field {s : ℕ} (hs : 0<s) {r : ℝ}
    (hr : r^3+(s:ℝ)*r+s=0) {z : ℂ} (hz : z∈splitField s) :
    z.re ∈ ℚ⟮r⟯ := by
  let A : IntermediateField ℚ ℝ := ℚ⟮r⟯
  let B := Real.sqrt (3*r^2+4*(s:ℝ))
  have hm : 0<3*r^2+4*(s:ℝ) := by positivity
  have hb : 0<B := Real.sqrt_pos.mpr hm
  have hbs : B^2=3*r^2+4*(s:ℝ) := Real.sq_sqrt hm.le
  have hrc : r∈A := IntermediateField.mem_adjoin_simple_self ℚ _
  have hbA : B^2∈A := hbs ▸ A.add_mem (A.mul_mem (A.natCast_mem 3) (A.pow_mem hrc 2))
                                         (A.mul_mem (A.natCast_mem 4) (A.natCast_mem s))
  let F := quadraticReal A B hb.ne' hbA
  have hle : splitField s ≤ F := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    change w^3+(s:ℂ)*w+s=0 at hw
    have hr' : (r:ℂ)^3+(s:ℂ)*r+s=0 := by exact_mod_cast hr
    have ff : (w-r)*(w^2+r*w+(r^2+s:ℝ))=0 := by
      push_cast
      linear_combination hw-hr'
    rcases mul_eq_zero.mp ff with hh|hh
    · have h : w=(r:ℂ) := sub_eq_zero.mp hh
      change w.re∈A ∧ B*w.im∈A
      simp [h,hrc]
    · push_cast at hh
      have hB : (B:ℂ)^2=3*(r:ℂ)^2+4*s := by exact_mod_cast hbs
      have hh' : (2*w+r)^2=(Complex.I*B)^2 := by
        rw [mul_pow,Complex.I_sq,hB]
        linear_combination 4*hh
      have hroot : w=(-r+(Complex.I*B))/2 ∨ w=(-r-(Complex.I*B))/2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with e|e
        · left; linear_combination e/2
        · right; linear_combination e/2
      rcases hroot with h|h <;> rw [h] <;>
        change _ ∈ A ∧ _ ∈ A
      · constructor
        · simpa [Complex.div_re] using A.div_mem (A.neg_mem hrc) (A.natCast_mem 2)
        · convert A.div_mem hbA (A.natCast_mem 2) using 1
          simp; ring
      · constructor
        · simpa [Complex.div_re] using A.div_mem (A.neg_mem hrc) (A.natCast_mem 2)
        · convert A.div_mem (A.neg_mem hbA) (A.natCast_mem 2) using 1
          simp; ring
  exact (hle hz).1
end CubicCollision
