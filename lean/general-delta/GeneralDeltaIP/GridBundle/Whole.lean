import GeneralDeltaIP.GridBundle.Basic
import GeneralDeltaIP.GridDepend.Results
import GeneralDeltaIP.GridLevel.Results

/-! # A dependency on independent circuit blocks uses whole blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A B S C D : Set E} {P : Set (Set E)}

theorem isolate (support : CircuitSupport) (s : S ⊆ ⋃₀ P) (d : Dep U S) (sep : Skew U P)
    (c : C ∈ P) : Dep U (S ∩ C) := by
  have sub : S \ C ⊆ ⋃₀ (P \ {C}) := by
    rintro x ⟨xs,xc⟩
    obtain ⟨D,hd,xd⟩ := s xs
    exact ⟨D,⟨hd,fun eq ↦ xc ((show D = C from eq) ▸ xd)⟩,xd⟩
  have dis : Disjoint (S ∩ C) (S \ C) := Set.disjoint_left.mpr fun _ a b ↦ b.2 a.2
  have eq := Nat.eq_zero_of_le_zero
    ((overlap_mono U (Set.inter_subset_right (s := S)) sub).trans_eq (sep C c))
  exact ((support U (S ∩ C)).2.2 _ dis eq (by rwa [Set.inter_union_sdiff])).1

theorem circuit_part (support : CircuitSupport) (circ : Circuit U C) (d : Dep U (S ∩ C)) :
    S ∩ C = ∅ ∨ C ⊆ S := by
  rcases (S ∩ C).eq_empty_or_nonempty with eq|ne
  · exact Or.inl eq
  obtain ⟨D,sub,h⟩ := (support U _).2.1 d ne
  right
  refine Set.Subset.trans ?_ (sub.trans Set.inter_subset_left)
  by_contra bad
  have rank := circ.minimal D ⟨sub.trans Set.inter_subset_right,bad⟩
  exact h.dep.ne rank

theorem blockBundle : BlockBundle := by
  intro E _ U A P ε h same
  refine ⟨h.toPieces,?_,?_⟩
  · intro S sub dep C c
    have d := dep.pin A
    have eq : S \ A = S := Set.Subset.antisymm Set.sdiff_subset
      fun _ s ↦ ⟨s,Set.disjoint_left.mp h.outside.symm (sub s)⟩
    rw [eq] at d
    exact circuit_part circuitSupport (h.circuit C c) (isolate circuitSupport sub d h.skew c)
  · intro C c D d ne
    have l := same C c
    have r := same D d
    by_cases z : ε = 0
    · exact (h.zero c (l.trans z)).dependency.add (h.zero d (r.trans z)).dependency (h.apart C c D d ne)
    have := h.one c
    exact (h.pair_pos c d ne (by omega) (by omega)).dependency

end GroupOptimization.GeneralDeltaIP.Grid
