import GeneralDeltaChallenges.TerraceTraverse

/-! # Reading the surviving edges between the chosen levels -/

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Scenery

theorem clear : Clear := by
  intro E V M n G S p H U f o t R i j P c A B X L levels pos bound move
  have original (x : V) (hx : c x ∈ X) : x ∈ active f i j := by
    change i ≤ f x ∧ f x ≤ j
    rw [← move.level x]
    exact hx.2
  have touched (e : E) (he : e ∈ G.graph \ S)
      (hit : c (G.a e) ∈ X ∨ c (G.b e) ∈ X) : e ∈ A ∪ B := by
    have mem : e ∈ touches G S f i j := ⟨he,hit.imp (original _) (original _)⟩
    by_cases h : e ∈ across G H f
    · exact Or.inl ⟨mem,h⟩
    exact Or.inr ⟨mem,h⟩
  refine ⟨Subtype.val_injective,?_,fun e ↦ e.property.2,?_,?_,?_⟩
  · rintro _ ⟨⟨e,he⟩,rfl⟩
    have small := (original (G.a e) he.2.1).2
    have miss : e ∉ S := by
      intro hs
      have large := (levels.deep e hs).1
      omega
    have hg := levels.net.edges he.1.1
    rcases touched e ⟨hg,miss⟩ (Or.inl he.2.1) with ha | hb
    · exact Or.inl ⟨ha,fun hp ↦ he.1.2 (Or.inl ⟨ha,hp⟩)⟩
    exact Or.inr ⟨hb,by_contra fun hp ↦ he.1.2 (Or.inr ⟨hb,hp⟩)⟩
  · apply Set.disjoint_left.mpr
    intro x hx rim
    obtain ⟨low,high⟩ := hx.2
    rcases levels.margin.border rim with rfl | zero
    · have deep := levels.net.grid.deep none _ levels.net.grid.apex
      omega
    have eq := zero.2
    omega
  · intro k hk
    have high := hk.2.2
    have deep := levels.margin.roots k
    omega
  intro e he
  exact ⟨fun ha ↦ he.2 (touched e he.1 (Or.inl ha)),
    fun hb ↦ he.2 (touched e he.1 (Or.inr hb))⟩

end GroupOptimization.GeneralDeltaIP.Terrace
