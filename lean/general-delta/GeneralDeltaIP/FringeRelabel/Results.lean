import GeneralDeltaChallenges.FringeEdit
import GeneralDeltaIP.PartialDeviceAlign.Results

/-! # Retaining the original coordinates across the fringe edit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

theorem relabel : Relabel := by
  intro E I F _ _ _ U Z e R i A b dist agree
  refine ⟨U,copies Z e.symm,Or.inl rfl,?_,?_,?_⟩
  · have bound : distance (copies (copies U e) e.symm) (copies Z e.symm) ≤ b :=
      (distance_map_le (copies U e) Z (read (ZMod 2) e.symm)).trans dist
    rwa [copies_leftInverse (π := (e : E → I)) (σ := (e.symm : I → E)) U e.apply_symm_apply] at bound
  · rw [copies_comp,show e.symm ∘ (e ∘ i) ∘ Subtype.val =
      i ∘ (Subtype.val : A → F) from funext fun a ↦ e.symm_apply_apply (i a)]
    exact agree.1
  rw [dual_copies_equiv,copies_comp,show e.symm ∘ (e ∘ i) ∘ Subtype.val =
    i ∘ (Subtype.val : A → F) from funext fun a ↦ e.symm_apply_apply (i a)]
  exact agree.2

end GroupOptimization.GeneralDeltaIP.Fringe
