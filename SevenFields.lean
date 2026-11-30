import Pair

noncomputable section
namespace CubicCollision
set_option linter.unusedSimpArgs false

def quad (a b c : ℚ) (x : ℂ) : ℂ := (a:ℂ)*x^2+(b:ℂ)*x+(c:ℂ)

private theorem quad_mem (K : IntermediateField ℚ ℂ) (a b c : ℚ) {x : ℂ} (hx : x ∈ K) :
    quad a b c x ∈ K := by
  exact K.add_mem (K.add_mem (K.mul_mem (K.algebraMap_mem a) (K.pow_mem hx 2))
    (K.mul_mem (K.algebraMap_mem b) hx)) (K.algebraMap_mem c)

private theorem quadratic_maps {s t : ℕ} (a b c d e f : ℚ)
    (forward : ∀ x ∈ roots s, quad a b c x ∈ roots t)
    (backward : ∀ x ∈ roots t, quad d e f x ∈ roots s)
    (leftinv : ∀ x ∈ roots s, quad d e f (quad a b c x)=x)
    (rightinv : ∀ x ∈ roots t, quad a b c (quad d e f x)=x) :
    splitField s=splitField t := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [← leftinv x hx]
    exact quad_mem _ _ _ _ (IntermediateField.subset_adjoin _ _ (forward x hx))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [← rightinv x hx]
    exact quad_mem _ _ _ _ (IntermediateField.subset_adjoin _ _ (backward x hx))

theorem example_1_300763 : splitField 1 = splitField 300763 := by
  apply quadratic_maps (201) (335) (134) (-3/884333) (28/13199) (-134/197)
  · intro x hx
    simp only [roots, Set.mem_ofPred_eq, Nat.cast_one] at *
    change x^3+1*x+1=0 at hx
    change (quad (201) (335) (134) x)^3+300763*(quad (201) (335) (134) x)+300763=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (8120601*x^3 + 40603005*x^2 + 75792276*x + 43009109) * hx
  · intro x hx
    change x^3+300763*x+300763=0 at hx
    simp only [roots, Set.mem_ofPred_eq, Nat.cast_one]
    change (quad (-3/884333) (28/13199) (-134/197) x)^3+1*(quad (-3/884333) (28/13199) (-134/197) x)+1=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-27/691588072658554037*x^3 + 756/10322210039679911*x^2 - 45/782044854889*x + 38863/2299445319599) * hx
  · intro x hx
    simp only [roots, Set.mem_ofPred_eq, Nat.cast_one] at *
    change x^3+1*x+1=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-27/197*x - 90/197) * hx
  · intro x hx
    change x^3+300763*x+300763=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (27/11672311267*x - 504/174213601) * hx
#print axioms example_1_300763

theorem example_2_208974222 : splitField 2 = splitField 208974222 := by
  apply quadratic_maps (-2826) (-7065) (-3768) (-2/361378989) (-83/767259) (-1256/1629)
  · intro x hx
    change x^3+2*x+2=0 at hx
    change (quad (-2826) (-7065) (-3768) x)^3+208974222*(quad (-2826) (-7065) (-3768) x)+208974222=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-22569215976*x^3 - 169269119820*x^2 - 468311231502*x - 420351647553) * hx
  · intro x hx
    change x^3+208974222*x+208974222=0 at hx
    change (quad (-2/361378989) (-83/767259) (-1256/1629) x)^3+2*(quad (-2/361378989) (-83/767259) (-1256/1629) x)+2=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-8/47194207285015276027575669*x^3 - 332/33400005155707909432113*x^2 - 10/43531591230220707*x - 884515/451674917923754979) * hx
  · intro x hx
    change x^3+2*x+2=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-8/181*x - 40/181) * hx
  · intro x hx
    change x^3+208974222*x+208974222=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-8/92423760573717*x - 664/196228791027) * hx
#print axioms example_2_208974222

theorem example_4_3456000 : splitField 4 = splitField 3456000 := by
  apply quadratic_maps (180) (720) (480) (-1/2721600) (13/11340) (-160/189)
  · intro x hx
    change x^3+4*x+4=0 at hx
    change (quad (180) (720) (480) x)^3+3456000*(quad (180) (720) (480) x)+3456000=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (5832000*x^3 + 69984000*x^2 + 303264000*x + 443232000) * hx
  · intro x hx
    change x^3+3456000*x+3456000=0 at hx
    change (quad (-1/2721600) (13/11340) (-160/189) x)^3+4*(quad (-1/2721600) (13/11340) (-160/189) x)+4=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-1/20159181213696000000*x^3 + 13/27998862796800000*x^2 - 1/617258880000*x + 11909/5833096416000) * hx
  · intro x hx
    change x^3+4*x+4=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-1/84*x - 2/21) * hx
  · intro x hx
    change x^3+3456000*x+3456000=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (1/41150592000*x - 13/85730400) * hx
#print axioms example_4_3456000

theorem example_12_54 : splitField 12 = splitField 54 := by
  apply quadratic_maps (-3/10) (-9/5) (-12/5) (-1/27) (-4/9) (-4/3)
  · intro x hx
    change x^3+12*x+12=0 at hx
    change (quad (-3/10) (-9/5) (-12/5) x)^3+54*(quad (-3/10) (-9/5) (-12/5) x)+54=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-27/1000*x^3 - 243/500*x^2 - 81/25*x - 1863/250) * hx
  · intro x hx
    change x^3+54*x+54=0 at hx
    change (quad (-1/27) (-4/9) (-4/3) x)^3+12*(quad (-1/27) (-4/9) (-4/3) x)+12=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-1/19683*x^3 - 4/2187*x^2 - 2/81*x - 86/729) * hx
  · intro x hx
    change x^3+12*x+12=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-1/300*x - 1/25) * hx
  · intro x hx
    change x^3+54*x+54=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-1/2430*x - 4/405) * hx
#print axioms example_12_54

theorem example_12_48000 : splitField 12 = splitField 48000 := by
  apply quadratic_maps (-6) (-56) (-48) (-3/101200) (-41/2530) (-240/253)
  · intro x hx
    change x^3+12*x+12=0 at hx
    change (quad (-6) (-56) (-48) x)^3+48000*(quad (-6) (-56) (-48) x)+48000=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-216*x^3 - 6048*x^2 - 59040*x - 197216) * hx
  · intro x hx
    change x^3+48000*x+48000=0 at hx
    change (quad (-3/101200) (-41/2530) (-240/253) x)^3+12*(quad (-3/101200) (-41/2530) (-240/253) x)+12=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-27/1036433728000000*x^3 - 1107/25910843200000*x^2 - 63/2560360000*x - 319883/64777108000) * hx
  · intro x hx
    change x^3+12*x+12=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-27/25300*x - 126/6325) * hx
  · intro x hx
    change x^3+48000*x+48000=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-27/5120720000*x - 369/64009000) * hx
#print axioms example_12_48000

theorem example_30_1270423980 : splitField 30 = splitField 1270423980 := by
  apply quadratic_maps (285) (6156) (5700) (-5/4368157038) (851/5473881) (-13300/13719)
  · intro x hx
    change x^3+30*x+30=0 at hx
    change (quad (285) (6156) (5700) x)^3+1270423980*(quad (285) (6156) (5700) x)+1270423980=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (23149125*x^3 + 1500063300*x^2 + 33095841030*x + 247596003666) * hx
  · intro x hx
    change x^3+1270423980*x+1270423980=0 at hx
    change (quad (-5/4368157038) (851/5473881) (-13300/13719) x)^3+30*(quad (-5/4368157038) (851/5473881) (-13300/13719) x)+30=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-125/83347912938919080553842178872*x^3 + 21275/34815335396373884943125388*x^2 - 5/58891345397002881*x + 1317477977/328031878534436513682) * hx
  · intro x hx
    change x^3+30*x+30=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-125/1344462*x - 900/224077) * hx
  · intro x hx
    change x^3+1270423980*x+1270423980=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (125/334750805414542692*x - 21275/209743612415127) * hx
#print axioms example_30_1270423980

theorem example_54_48000 : splitField 54 = splitField 48000 := by
  apply quadratic_maps (20/27) (260/9) (80/3) (-3/101200) (171/5060) (-240/253)
  · intro x hx
    change x^3+54*x+54=0 at hx
    change (quad (20/27) (260/9) (80/3) x)^3+48000*(quad (20/27) (260/9) (80/3) x)+48000=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (8000/19683*x^3 + 104000/2187*x^2 + 152000/81*x + 18184000/729) * hx
  · intro x hx
    change x^3+48000*x+48000=0 at hx
    change (quad (-3/101200) (171/5060) (-240/253) x)^3+54*(quad (-3/101200) (171/5060) (-240/253) x)+54=0
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-27/1036433728000000*x^3 + 4617/51821686400000*x^2 - 1053/10241440000*x + 5185053/129554216000) * hx
  · intro x hx
    change x^3+54*x+54=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (-1/61479*x - 26/20493) * hx
  · intro x hx
    change x^3+48000*x+48000=0 at hx
    simp only [quad, Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg] at *
    linear_combination (1/1536216000*x - 19/12801800) * hx
#print axioms example_54_48000

end CubicCollision
