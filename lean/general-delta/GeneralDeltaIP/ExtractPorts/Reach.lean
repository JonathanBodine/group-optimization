import GeneralDeltaChallenges.PortMatching
import GroupOptimization.Digraph.Menger

/-! # Extracting a linkage from injective successors

If no target survives a deletion, every reachable vertex still has
a successor. These successors and all sources fit in the union of
the reachable and deleted sets. The two former sets are disjoint,
so at least as many vertices were deleted as there are sources.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.ExtractPorts

open DirectedPaths Finset
open scoped Classical

variable {U : Type} {D : Digraph U} {S T X : Finset U}

private theorem extend {s x y : U} (h : WalkAvoiding D s x X)
    (step : x = y ∨ D.Adj x y) (safe : y ∉ X) : WalkAvoiding D s y X := by
  rcases step with rfl | edge
  · exact h
  obtain ⟨p, rfl, rfl, avoid⟩ := h
  have chain : (p.verts ++ [y]).IsChain D.Adj := by
    apply p.chain.append (by simp)
    simpa [List.getLast?_eq_some_getLast p.nonempty, DirWalk.finish] using edge
  let q : DirWalk D := ⟨_, by simp, chain⟩
  refine ⟨q, List.head_append_of_ne_nil p.nonempty, List.getLast_append_singleton _, ?_⟩
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact avoid z hz
  · rwa [List.mem_singleton.mp hz]

theorem linkage [Fintype U] [DecidableEq U] (f : U → U)
    (inj : ∀ x ∉ T, ∀ y ∉ T, f x = f y → x = y)
    (miss : ∀ x ∉ T, f x ∉ S)
    (step : ∀ x ∉ T, x = f x ∨ D.Adj x (f x)) :
    ∃ L : Linkage D S.card, L.starts ⊆ S ∧ L.ends ⊆ T := by
  apply (setMenger D S T S.card).mpr
  intro X small
  by_contra no
  let R := univ.filter fun x ↦ ∃ s ∈ S, WalkAvoiding D s x X
  have reach (x) : x ∈ R ↔ ∃ s ∈ S, WalkAvoiding D s x X := by simp [R]
  have away (x) (hx : x ∈ R) : x ∉ T := by
    obtain ⟨s, hs, path⟩ := (reach x).mp hx
    exact fun hit ↦ no ⟨s, hs, x, hit, path⟩
  have dis : Disjoint S (R.image f) := by
    apply disjoint_left.mpr
    intro y hy hit
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hit
    exact miss x (away x hx) hy
  have onR : Set.InjOn f R := fun x hx y hy ↦ inj x (away x hx) y (away y hy)
  have sub : S ∪ R.image f ⊆ R ∪ X := by
    intro y hy
    by_cases hit : y ∈ X
    · exact mem_union_right _ hit
    apply mem_union_left
    apply (reach y).mpr
    rcases mem_union.mp hy with hs | hi
    · let p : DirWalk D := ⟨[y], by simp, by simp⟩
      exact ⟨y, hs, p, rfl, rfl, by simpa [DirWalk.Avoids, p]⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    obtain ⟨s, hs, path⟩ := (reach x).mp hx
    exact ⟨s, hs, extend path (step x (away x hx)) hit⟩
  have bound := (card_le_card sub).trans (card_union_le R X)
  rw [card_union_of_disjoint dis, card_image_of_injOn onR] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Flow.ExtractPorts
