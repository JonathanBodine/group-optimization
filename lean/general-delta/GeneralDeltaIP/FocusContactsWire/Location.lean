import GeneralDeltaIP.FocusWire.Basic

/-! # Possible outputs of an isolated packet -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Mark Finset Function
open scoped Classical

namespace Wire

variable {M V : Type} [Fintype M] {G : Ends M V} {H : Set V}
    {x : (V ⊕ M) → Bits M} {z : Bits M} {c : V ⊕ M}

/-- An edge can contribute at its unselected ends, or on the edge itself
if both ends are selected. -/
def Place (G : Ends M V) (H : Set V) (i : M) : V ⊕ M → Prop
  | .inl u => u ∉ H ∧ Incident G i u
  | .inr j => i = j ∧ G.tail i ∈ H ∧ G.head i ∈ H

theorem locate {d : V ⊕ M} (hit : d ∈ support (test G H (isolate c z))) :
    ∃ i ∈ packet G H c, Place G H i d := by
  rw [mem_support] at hit
  cases d with
  | inl u =>
    rw [test_vertex] at hit
    split at hit
    · exact (hit rfl).elim
    next hu =>
      obtain ⟨i,_,nz⟩ := exists_ne_zero_of_sum_ne_zero hit
      refine ⟨i,Or.inl ?_,hu,?_⟩
      · by_contra ne
        exact nz (by simp [values,isolate,ne])
      by_contra h
      simp only [Incident,not_or] at h
      exact nz (by simp [Ends.diff,h.1,h.2])
  | inr i =>
    rw [test_edge] at hit
    refine ⟨i,?_,rfl,?_⟩
    · by_contra h
      change ¬ (first G H i = c ∨ last G H i = c) at h
      exact hit (by simp [isolate,(not_or.mp h).1,(not_or.mp h).2])
    by_contra h
    have eq : first G H i = last G H i := by
      unfold first last owner
      split_ifs <;> grind
    exact hit (by rw [eq,sub_self])

omit [Fintype M] in
theorem selected {v : V} {i : M} (hi : i ∈ packet G H (.inl v)) :
    v ∈ H ∧ Incident G i v := by
  simp only [packet,Set.mem_ofPred_eq,first,last,owner,Incident] at *
  split_ifs at hi <;> grind

omit [Fintype M] in
theorem unselected {j i : M} (hi : i ∈ packet G H (.inr j)) :
    i = j ∧ G.tail i ∉ H ∧ G.head i ∉ H := by
  simp only [packet,Set.mem_ofPred_eq,first,last,owner] at hi
  split_ifs at hi <;> grind

omit [Fintype M] in
theorem place_star {v a : V} {i : M} {d : V ⊕ M} (hv : v ∈ H)
    (meet : Meets G i v a) (hd : Place G H i d) :
    d = if a ∈ H then .inr i else .inl a := by
  unfold Meets at meet
  cases d <;> simp only [Place,Incident] at hd <;> split <;> grind

end Wire

end GroupOptimization.GeneralDeltaIP.Focus
