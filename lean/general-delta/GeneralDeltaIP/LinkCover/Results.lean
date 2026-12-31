import GeneralDeltaIP.LinkCover.Next
import GeneralDeltaIP.CriticalLift.Sites

/-! # A linkage gives a permutation of the available ports

All marked sources occur as starts since their number is the size
of the linkage. A successor therefore avoids the source set. Reversing
its sign brings it back to the available set, where injectivity gives
a permutation by finiteness.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths LinkCover
open scoped Classical

private theorem choose_steps {U : Type} {D : Digraph U} {S T : Finset U}
    (joins : Joins D S T S.card) :
    ∃ (L : Linkage D S.card) (next : U → U), ∀ x, x ∉ T → Next L x (next x) ∧ next x ∉ S := by
  obtain ⟨L, left, right⟩ := joins
  have eq : L.starts = S := eq_of_subset_of_card_le left (starts_card L).ge
  have pick (x) : ∃ y, x ∉ T → Next L x y := by
    by_cases hx : x ∉ T
    · obtain ⟨y, hy⟩ := successor L x (fun e ↦ hx (right e))
      exact ⟨y, fun _ ↦ hy⟩
    exact ⟨x, fun mem ↦ (hx mem).elim⟩
  choose next step using pick
  exact ⟨L, next, fun x hx ↦ ⟨step x hx, eq ▸ (step x hx).not_start⟩⟩

theorem linkCover : LinkCover := by
  intro V _ D S _ joins
  obtain ⟨L, next, chosen⟩ := choose_steps joins
  have step (x) (hx : x ∈ available S) := chosen x (mem_sdiff.mp hx).2
  have inj : Function.Injective (mate (V := V)) :=
    Function.LeftInverse.injective (g := mate) mate_twice
  have self : Set.MapsTo (mate ∘ next) (available S) (available S) := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro mem
    obtain ⟨y, hy, e⟩ := mem_image.mp mem
    have ny : next x ∈ S := inj e ▸ hy
    exact (step x hx).2 ny
  refine ⟨mate ∘ next, ((available S).finite_toSet.injOn_iff_bijOn_of_mapsTo self).mp ?_, ?_⟩
  · exact fun x hx y hy e ↦ (step x hx).1.injective ((inj e).symm ▸ (step y hy).1)
  intro x hx
  rcases (step x hx).1.adj with same | edge
  · exact Or.inl (congrArg mate same.symm)
  exact Or.inr (by simpa only [Function.comp_apply, mate_twice] using edge)

end GroupOptimization.GeneralDeltaIP.Flow
