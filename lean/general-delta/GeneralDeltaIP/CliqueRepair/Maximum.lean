import GeneralDeltaChallenges.CliqueClean

/-! # Maximizing clean sections by rank and then by active marks -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Block Module
open scoped Classical

theorem maximum {E M : Type} [Fintype E] [Fintype M] (T : Rel E M) :
    ∃ s r, Maximum T s r := by
  let F := univ.filter fun S : Set (E ⊕ M) ↦ Clean (center T S)
  have ne : F.Nonempty := by
    refine ⟨Set.univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro x hx nonzero
    exact (nonzero (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,Set.mem_univ _⟩)).elim
  let rank := fun S ↦ finrank (ZMod 2) (center T S)
  obtain ⟨I,hI,top⟩ := F.exists_max_image rank ne
  let G := F.filter fun S ↦ rank S = rank I
  have gne : G.Nonempty := ⟨I,mem_filter.mpr ⟨hI,rfl⟩⟩
  obtain ⟨J,hJ,best⟩ := G.exists_max_image (fun S ↦ (active (center T S)).ncard) gne
  obtain ⟨mem,eq⟩ := mem_filter.mp hJ
  refine ⟨rank I,_,⟨center T J,⟨J,rfl⟩,(mem_filter.mp mem).2,eq,rfl⟩,?_⟩
  rintro _ ⟨S,rfl⟩ clean
  have hs : S ∈ F := mem_filter.mpr ⟨mem_univ _,clean⟩
  exact ⟨top S hs,fun h ↦ best S (mem_filter.mpr ⟨hs,h⟩)⟩

end GroupOptimization.GeneralDeltaIP.Relations
