import GeneralDeltaIP.CriticalStep.Component

/-! # Clearing and covering physical cycles

A transversal for projected live sets inside the chosen component
can be combined with one outside its projection. If every cyclic
support meets the projection and the component contains opposite
states, it contains every strong live set in the region.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Critical

open Finset Packing BrambleWall
open scoped Classical

variable {V I : Type} {f : I → Dart V} {H : Finset V} {S : Finset (State V)} {b k : ℕ}

theorem project (clear : Clears (directed f) S k) :
    ∃ Y : Finset V, Y.card ≤ k ∧ ∀ T ⊆ S, Live (directed f) T → ¬ Disjoint (sites T) Y := by
  obtain ⟨X, hx, hit⟩ := clear
  refine ⟨sites X, card_image_le.trans hx, ?_⟩
  intro T ht live
  obtain ⟨x, h, m⟩ := not_disjoint_iff.mp (hit T ht live)
  exact not_disjoint_iff.mpr ⟨x.1, mem_image_of_mem _ h, mem_image_of_mem _ m⟩

theorem Block.clear [Fintype V] (block : Block f H S)
    (outside : SiteClear f (H \ sites S) b)
    (inside : ∃ Y : Finset V, Y.card ≤ k ∧
      ∀ T ⊆ S, Live (directed f) T → ¬ Disjoint (sites T) Y) :
    SiteClear f H (b+k) := by
  obtain ⟨X, hx, hitX⟩ := outside
  obtain ⟨Y, hy, hitY⟩ := inside
  refine ⟨X ∪ Y, (card_union_le _ _).trans (add_le_add hx hy), ?_⟩
  rintro _ sub ⟨A, live, rfl⟩ miss
  obtain ⟨T, ht, lt, st⟩ := strong_core live
  have incl := (sites_mono ht).trans sub
  obtain ⟨dx, dy⟩ := disjoint_union_right.mp (miss.mono_left (sites_mono ht))
  by_cases sep : Disjoint (sites S) (sites T)
  · exact hitX _ (subset_sdiff.mpr ⟨incl, sep.symm⟩) ⟨_, lt, rfl⟩ dx
  rcases block.orient incl st lt sep with h | h
  · exact hitY T h lt dy
  exact hitY _ h (mate_live st lt) (by rwa [sites_reverse])

theorem Block.center (block : Block f H S) (bad : ¬ Sheet S)
    (all : ∀ A ⊆ H, SiteCycle f A → ¬ Disjoint A (sites S)) : Center f H S := by
  have stable := block.stable bad
  refine ⟨block.sub, block.live, block.strong, stable, ?_⟩
  intro T sub strong live
  have meet := all _ sub ⟨T, live, rfl⟩
  rcases block.orient sub strong live (fun h ↦ meet h.symm) with h | h
  · exact h
  intro x hx
  have := stable _ (h (mem_image_of_mem mate hx))
  rwa [mate_twice] at this

end GroupOptimization.GeneralDeltaIP.Flow.Critical
