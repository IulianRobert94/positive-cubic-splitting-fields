import GeneratorModel
import ExactTable
import RowSound
import SevenFields

namespace CubicCertificate

private theorem valid_of_mem {row : Cert} (hrow : row ∈ table) : exactValid row = true :=
  List.all_eq_true.mp checked row hrow

theorem GeneratorModel.in_seven {s t : ℕ} (hs : 0<s) (hlt : s<t) (m : GeneratorModel s t) :
    ((s:ℤ),(t:ℤ)) ∈ seven := by
  have hm:=m.bounds_mem hs (by omega) (by omega)
  rw [← covered] at hm
  obtain ⟨row,hrow,pair⟩ := List.mem_map.mp hm
  have T : row.t=m.T := congrArg Prod.fst pair
  have H : row.h=m.h := congrArg Prod.snd pair
  have vr:=valid_of_mem hrow
  obtain ⟨ha,hb,hna,hnb⟩ := m.integer_powers
  rw [←T,←H] at ha hb hna hnb
  have ina:=(rowSound row vr m.A).mp ha
  have inb:=(rowSound row vr m.B).mp hb
  let ps:=row.roots.map (fun k => tr row.t row.h (xp row.t row.h 0 (-k))-3)
  have hsa : (s:ℤ)∈ps := List.mem_map.mpr ⟨m.A,ina,hna⟩
  have htb : (t:ℤ)∈ps := List.mem_map.mpr ⟨m.B,inb,hnb⟩
  have hpair : ((s:ℤ),(t:ℤ)) ∈ positivePairs row := by
    apply List.mem_flatMap.mpr
    refine ⟨_,hsa,List.mem_filterMap.mpr ⟨_,htb,?_⟩⟩
    have hp : 0<(s:ℤ) ∧ (s:ℤ)<(t:ℤ) := by exact_mod_cast And.intro hs hlt
    simp [hp,hs.ne']
  have memAll : ((s:ℤ),(t:ℤ)) ∈ table.flatMap positivePairs :=
    List.mem_flatMap.mpr ⟨row,hrow,hpair⟩
  apply List.mem_toFinset.mp
  rw [← reported]
  exact List.mem_toFinset.mpr memAll

theorem equality_of_listed {s t : ℕ} (h : ((s:ℤ),(t:ℤ))∈seven) :
    CubicCollision.splitField s = CubicCollision.splitField t := by
  simp only [seven,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h
  all_goals rcases h with ⟨hs,ht⟩
  all_goals norm_cast at hs ht
  all_goals subst s; subst t
  first | exact CubicCollision.example_1_300763
  first | exact CubicCollision.example_2_208974222
  first | exact CubicCollision.example_4_3456000
  first | exact CubicCollision.example_12_54
  first | exact CubicCollision.example_12_48000
  first | exact CubicCollision.example_30_1270423980
  first | exact CubicCollision.example_54_48000

#print axioms GeneratorModel.in_seven
#print axioms equality_of_listed
end CubicCertificate
