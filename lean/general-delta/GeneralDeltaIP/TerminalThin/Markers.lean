import GeneralDeltaIP.TerminalLoad.Basic

/-! # The cells that lose a marker lie entirely in the other span -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}
variable [Fintype E] [Fintype J] {Y : Space E} {x : Bits E} {j : J}
    {S : Set (Marker X c)}

theorem marker_piece (miss : ¬piece X c j ≤ A ⊔ (only S).map (load X c)) :
    piece X c j ≤ (only Sᶜ).map (load X c) := by
  let Y := A ⊔ (only S).map (load X c)
  let W := (only Sᶜ).map (load X c)
  have raw (z) (hz : z ∈ piece X c j) (no : z ∉ Y) : z ∈ W := by
    let a : Marker X c := ⟨j,z,hz⟩
    have place (T : Set (Marker X c)) (hit : a ∈ T) :
        z ∈ (only T).map (load X c) := by
      refine ⟨_,Pair.mem_onSet.mpr ⟨Submodule.mem_top,?_⟩,load_single X c a⟩
      intro b hb
      by_cases eq : b = a
      · rwa [eq]
      exact (hb (Pi.single_eq_of_ne eq _)).elim
    exact place Sᶜ (fun ha ↦ no ((show (only S).map (load X c) ≤ Y from le_sup_right)
      (place S ha)))
  intro z hz
  by_cases hy : z ∈ Y
  · obtain ⟨u,hu,out⟩ := Set.not_subset.mp (show ¬(piece X c j : Set (Bits E)) ⊆ Y from miss)
    have m := raw (z+u) ((piece X c j).add_mem hz hu)
      (fun h ↦ out ((Y.add_mem_iff_right hy).mp h))
    exact (W.add_mem_iff_left (raw u hu out)).mp m
  exact raw z hz hy

theorem marker_small (split : Clique.Independent X c)
    (hx : x ∈ X) (away : ∀ i ∈ support x, ¬piece X c (c i) ≤ A ⊔ (only S).map (load X c)) :
    x ∈ (only Sᶜ).map (load X c) := by
  rw [← sum_pieces c x]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  by_cases hit : ∃ i ∈ support x, c i = j
  · obtain ⟨i,hi,rfl⟩ := hit
    exact marker_piece (away i hi) (mem_piece.mpr ⟨split _ _ hx,Set.support_indicator_subset ..⟩)
  have eq : (c ⁻¹' {j}).indicator x = 0 := by
    funext i
    by_cases h : i ∈ c ⁻¹' {j}
    · rw [Set.indicator_of_mem h]
      exact by_contra fun n ↦ hit ⟨i,n,h⟩
    exact Set.indicator_of_notMem h _
  rw [eq]
  exact Submodule.zero_mem _

end GroupOptimization.GeneralDeltaIP.Terminal
