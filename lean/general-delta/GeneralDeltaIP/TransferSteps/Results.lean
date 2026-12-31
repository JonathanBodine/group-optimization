import GeneralDeltaChallenges.TransferSteps

/-! # Restoring the extra value after exchanging the input signals

Save the extra value plus the shift coefficient times the nearer input.
Use that input as the new extra value. The round trip for the other input
uses the same shift in each direction. The last return cancels the shift
included in storage.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem sequence : Sequence := by
  intro use d m
  have p₁ := m.chain m.keep m.park
  have p₂ := m.chain p₁ (m.chain m.put m.inside)
  have p₃ := m.chain p₂ (m.chain m.right m.get)
  have p₄ := m.chain p₃ (m.chain m.outside m.further)
  have p₅ := m.chain p₄ (m.chain m.left m.outside)
  have p₆ := m.chain p₅ (m.chain m.fetch m.left)
  refine ⟨_,m.chain p₆ m.put,?_⟩
  intro a
  simp only [Function.comp_apply, save, stash, loadExtra, inward, sendRight, unloadExtra,
    outward, moveFar, sendLeft, restore, add_assoc, CharTwo.add_self_eq_zero,
    add_zero, and_self]

end GroupOptimization.GeneralDeltaIP.Transfer
