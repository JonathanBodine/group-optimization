import GeneralDeltaChallenges.RelationFresh
import GeneralDeltaIP.GroupReps.Basic

/-! # Clearing nonrepresentatives in a grouped section

Move the parity of each old group to its representative. The correction
has zero collapsed word, so it lifts to a word of the old section.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Short

open Function
open scoped Classical

variable {E M I : Type} [Fintype M] [Fintype I] {T L : Rel E M} {s r : ℕ}
  {g : M → I} {C : Space I} {f : I → M}

theorem clear (grp : Grouped T L s r g C) (rep : Reps L g f) (y : Bits (E ⊕ M)) :
    ∃ u ∈ L, support (marks E M (y-u)) ⊆ Set.range f ∪ (active L)ᶜ := by
  let z := (active L).indicator (marks E M y)
  let w := (Set.range f).indicator (collapse g z ∘ g)
  have sw : support w ⊆ Set.range f := Set.support_indicator_subset ..
  have eq : collapse g w = collapse g z := by
    funext i
    rw [Representatives.at_rep rep sw]
    simp [w,rep.2 i]
  have sub : support (z-w) ⊆ active L := by
    intro a ha
    by_contra dead
    have out : a ∉ Set.range f := by
      rintro ⟨i,rfl⟩
      exact dead (rep.1 i)
    exact ha (by simp [z,w,out,dead])
  have code : collapse g (z-w) ∈ C := by
    rw [map_sub,eq,sub_self]
    exact C.zero_mem
  obtain ⟨u,hu,read⟩ := grp.lift sub code
  refine ⟨u,hu,?_⟩
  intro a ha
  by_contra miss
  have out : a ∉ Set.range f := fun h ↦ miss (.inl h)
  have act : a ∈ active L := by_contra fun ne ↦ miss (.inr ne)
  apply ha
  rw [map_sub,read]
  simp [z,w,act,out]

end GroupOptimization.GeneralDeltaIP.Relations.Short
