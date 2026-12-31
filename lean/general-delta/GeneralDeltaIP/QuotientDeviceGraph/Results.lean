import GeneralDeltaChallenges.QuotientList

/-! # Reading the quotient coordinates from a graphic list -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Relations Replication Focus Device

theorem le_product {E C : Type} (U : Space E) (t : E → C) : U ≤ product U t := by
  intro x hx
  rw [product,Submodule.mem_iInf]
  exact fun _ ↦ ⟨x,hx,rfl⟩

private theorem read_graph {I M : Type} {X : Space I} (h : Clique.Graphical X)
    (l : M → I) : Clique.Graphical (copies X l) := by
  obtain ⟨V,inst,a,b,rfl⟩ := h
  refine ⟨V,inst,a ∘ l,b ∘ l,?_⟩
  rw [copies,← LinearMap.range_comp]
  rfl

theorem graph : Graph := by
  intro E M C _ _ _ U t s f showList graphic
  let A := dual (pieces U t)
  have witness (j : M) : ∃ i : ListIndex A, ∀ y ∈ U, Focus.tests A y i = f y j := by
    obtain ⟨x,hx,_,reading⟩ := showList.list.witness j
    rw [equations,showList.zero] at hx
    exact ⟨⟨x,hx⟩,fun y hy ↦ reading y (le_product U t hy)⟩
  choose l eq using witness
  have same : U.map f = copies (U.map (Focus.tests A)) l := by
    rw [copies,← Submodule.map_comp]
    have agree (y) (hy : y ∈ U) :
        (read (ZMod 2) l).comp (Focus.tests A) y = f y :=
      funext fun j ↦ eq j y hy
    exact le_antisymm (by rintro _ ⟨y,hy,rfl⟩; exact ⟨y,hy,agree y hy⟩)
      (by rintro _ ⟨y,hy,rfl⟩; exact ⟨y,hy,(agree y hy).symm⟩)
  rw [same]
  exact read_graph graphic l

end GroupOptimization.GeneralDeltaIP.QuotientDevice
