import GeneralDeltaIP.TerminalThin.Image
import GeneralDeltaIP.TerminalStable.Retag

/-! # A smaller stage would result from a low-order cut with a nonspanning terminal side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {E C M V J R : Type} {A X : Space E} {p : E → C} {c : E → J}
    {g : Bits E →ₗ[ZMod 2] Bits R} {f : Bits E →ₗ[ZMod 2] Bits M}
variable [Fintype E] [Fintype J] {Y : Space E} {x : Bits E} {j : J}
    {S : Set (Marker X c)}

omit [Fintype E] [Fintype J] in
theorem retained (le : Y ≤ X) (p : E → C) :
    piece Y (retag X Y c p) (.inl j) ≤ piece X c j := by
  intro z hz
  obtain ⟨hy,sub⟩ := mem_piece.mp hz
  refine mem_piece.mpr ⟨le hy,fun i hi ↦ ?_⟩
  have h : retag X Y c p i = .inl j := sub hi
  unfold retag at h
  split at h
  · exact Sum.inl.inj h
  contradiction

theorem combined (stage : Stage A p g X c)
    (eq : Y = A ⊔ (only S).map (load X c)) (u : C) :
    piece Y (retag X Y c p) (.inr u) ≤ Y ⊓ (only Sᶜ).map (load X c) := by
  intro z hz
  obtain ⟨hy,sub⟩ := mem_piece.mp hz
  refine ⟨hy,marker_small (A := A) stage.split ((eq.le.trans (marker_below stage)) hy) ?_⟩
  intro i hi
  have h : retag X Y c p i = .inr u := sub hi
  unfold retag at h
  rw [← eq]
  split at h
  · contradiction
  assumption

theorem thinBoundary : ThinBoundary := by
  intro E C J R _ _ _ _ A p g X c stage least ind S non
  by_contra! low
  rw [← marker_image] at low
  let Y := A ⊔ (only S).map (load X c)
  have le : Y ≤ X := marker_below stage
  have smaller : Stage A p g Y (retag X Y c p) := by
    refine ⟨le_sup_left,retag_refines stage.refines,
      retag_split stage.split le (stage.stable ind S),?_⟩
    rintro (j|u)
    · exact (Submodule.finrank_mono (Submodule.map_mono (retained le p))).trans (stage.small j)
    exact (Submodule.finrank_mono (Submodule.map_mono
      (combined (S := S) stage (Y := Y) rfl u))).trans (Nat.le_of_lt_succ low)
  have full := least _ _ smaller le
  apply non
  apply eq_top_iff.mpr
  intro x _
  exact in_markers.mpr (full ((load_range stage.split).le ⟨x,rfl⟩))

end GroupOptimization.GeneralDeltaIP.Terminal
