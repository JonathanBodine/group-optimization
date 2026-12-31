import GeneralDeltaIP.GridTransfer.Minor
import GeneralDeltaIP.Width.Basic

/-! # Transport a layout or a sequence of minor operations to a nearby space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP

open Finset Matrix Module Binary Function Replication
open scoped Classical

variable {K E F G : Type} [Field K] {U V : Submodule K (E → K)}
    {X : Submodule K (F → K)} {Y : Submodule K (G → K)}

theorem Minor.transport [Fintype E] (m : Minor U X) (V : Submodule K (E → K)) :
    ∃ Y : Submodule K (F → K), Minor V Y ∧ distance X Y ≤ distance U V := by
  induction m with
  | refl => exact ⟨_,.refl,le_rfl⟩
  | @project I W h S ih =>
    have := h.finite
    let := Fintype.ofFinite I
    obtain ⟨Z,m,d⟩ := ih
    exact ⟨_,m.project S,(distance_project_le W Z S).trans d⟩
  | @sectionSpace I W h S ih =>
    have := h.finite
    let := Fintype.ofFinite I
    obtain ⟨Z,m,d⟩ := ih
    exact ⟨_,m.sectionSpace S,(distance_sectionSpace_le W Z S).trans d⟩

theorem Grid.transferMinor : Grid.TransferMinor := by
  intro K E F _ _ _ U V X h
  obtain ⟨I,W,m,e,rfl⟩ := h
  let := Fintype.ofEquiv _ e
  obtain ⟨Z,p,d⟩ := m.transport V
  exact ⟨_,p.has.relabel e,(distance_map_le W Z (read K e)).trans d⟩

theorem Binary.Layout.nearby [Fintype E] (U : Submodule K (E → K)) {w : ℕ} {S : Set E}
    (h : Layout V w S) : Layout U (w + 2 * distance U V) S := by
  have step (A : Set E) (hc : cutOrder V A ≤ w) :=
    (cutOrder_le_add_two_mul_distance U V A).trans (Nat.add_le_add hc (le_refl (2 * distance U V)))
  induction h with
  | leaf hs hc => exact .leaf hs (step _ hc)
  | fork hd _ _ hc ih it => exact .fork hd ih it (step _ hc)

theorem Grid.nearbyWidth : Grid.NearbyWidth :=
  fun U V ↦ branchWidth_le_of_layout ((branchAtMost_width V).nearby U)

end GroupOptimization.GeneralDeltaIP
