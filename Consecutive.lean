import Classification

namespace CubicCollision

def consecutiveParameter (n : ℕ) := 27*n*(n+1)

private theorem increasing : StrictMono consecutiveParameter := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold consecutiveParameter
  nlinarith

private theorem uniqueIndex {n k : ℕ} (h : consecutiveParameter n=consecutiveParameter k) : n=k :=
  increasing.injective h

private theorem between {n d k : ℕ} (low : consecutiveParameter k<d)
    (high : d<consecutiveParameter (k+1)) (eq : consecutiveParameter n=d) : False := by
  rcases Nat.le_or_ge n k with h|h
  · have := increasing.monotone h
    omega
  · by_cases e : n=k
    · subst n; omega
    · have h' : k+1 ≤ n := by omega
      have := increasing.monotone h'
      omega

private theorem possible_index {n : ℕ} (val : consecutiveParameter n ∈ [1, 2, 4, 12, 30, 54, 48000, 300763, 3456000, 208974222, 1270423980]) :
    n=1 ∨ n=6859 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at val
  rcases val with v|v|v|v|v|v|v|v|v|v|v
  · exact (between (k:=0) (d:=1) (by decide) (by decide) v).elim
  · exact (between (k:=0) (d:=2) (by decide) (by decide) v).elim
  · exact (between (k:=0) (d:=4) (by decide) (by decide) v).elim
  · exact (between (k:=0) (d:=12) (by decide) (by decide) v).elim
  · exact (between (k:=0) (d:=30) (by decide) (by decide) v).elim
  · left; exact uniqueIndex (k:=1) (v.trans (by decide))
  · exact (between (k:=41) (d:=48000) (by decide) (by decide) v).elim
  · exact (between (k:=105) (d:=300763) (by decide) (by decide) v).elim
  · exact (between (k:=357) (d:=3456000) (by decide) (by decide) v).elim
  · exact (between (k:=2781) (d:=208974222) (by decide) (by decide) v).elim
  · right; exact uniqueIndex (k:=6859) (v.trans (by decide))

/-- Among the specializations 27n(n+1) attached to positive consecutive integers,
exactly two share their field with a different positive integral parameter. -/
theorem consecutive_exceptions (n : ℕ) (hn : 0<n) :
    (∃ t : ℕ, 0<t ∧ t≠consecutiveParameter n ∧ splitField t=splitField (consecutiveParameter n)) ↔
    n=1 ∨ n=6859 := by
  constructor
  · rintro ⟨t,ht,hd,he⟩
    apply possible_index
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    have hp : 0<consecutiveParameter n := by unfold consecutiveParameter; positivity
    rcases lt_or_gt_of_ne hd with h|h
    · have hh := (positive_classification ht h).mp he
      omega
    · have hh := (positive_classification hp h).mp he.symm
      omega
  · rintro (rfl|rfl)
    · exact ⟨12,by decide,by decide,example_12_54⟩
    · exact ⟨30,by decide,by decide,example_30_1270423980⟩

#print axioms consecutive_exceptions
end CubicCollision
