import GeneralDeltaIP.GraphicTables.Network
import GeneralDeltaIP.PortTree.Slots

/-! # Simultaneous realization of arc transfers

A sum of transfers fitting an individual slot still fits it, because
the trace is additive. To realize these sums together, copy each
coordinate from the witness at the unique slot using it.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing.Lanes

open Finset Assembly GraphPorts
open scoped Classical

variable {G I A : Type} [AddCommGroup G] {a k : ℕ} {P : Tables I a G}

private theorem fits (N : Network P k A) (S : Finset A) (i : I) :
    P.Fits i (transfers N S i) := by
  unfold transfers
  generalize he : S.filter (fun e ↦ N.slot e = i) = U
  have same : ∀ e ∈ U, N.slot e = i := by
    rw [← he]
    exact fun e h ↦ (mem_filter.mp h).2
  clear he
  induction U using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0, Hub.slot_zero _⟩
  | @insert e U ne ih =>
    obtain ⟨x, hx⟩ := ih (fun f hf ↦ same f (mem_insert_of_mem hf))
    have fit := P.fits _ _ _ (N.allow e)
    rw [same e (mem_insert_self ..)] at fit
    obtain ⟨y, hy⟩ := fit
    refine ⟨y + x, ?_⟩
    rw [sum_insert ne, ← hy, ← hx, Slots.read, Hub.slot_add]
    rfl

theorem realize_readings (N : Network P k A) (S : Finset A) :
    ∃ z, P.read z = transfers N S := by
  choose owner belongs using P.cover
  choose w hw using fits N S
  let z := fun l ↦ w (owner l) l
  have eq (i l) (hl : l ∈ (P.slot i).uses) : z l = w i l := by
    have he : owner l = i := by
      by_contra hn
      exact Set.disjoint_left.mp (P.apart _ _ hn) (belongs l) hl
    simp [z, he]
  refine ⟨z, funext fun i ↦ ?_⟩
  rw [← hw i]
  unfold Slots.read
  cases hs : P.slot i with
  | empty => rfl
  | single l => simp [Slot.trace, eq i l (by simp [hs, Slot.uses])]
  | triple f =>
    have he (p) := eq i (f p) (by rw [hs]; exact Set.mem_range_self p)
    simp [Slot.trace, he]

end GroupOptimization.GeneralDeltaIP.Packing.Lanes
