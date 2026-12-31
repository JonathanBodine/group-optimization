import GeneralDeltaChallenges.MarkCompare
import GeneralDeltaIP.Restore.Basic
import GeneralDeltaIP.Binary.CutOrder

/-! # Preserving the marked sums by a single sparse repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

theorem repair : Repair := by
  intro ι C _ V e M a ha sums link
  obtain ⟨U,hU,ha⟩ := regularDistance_le_iff.mp ha
  let F := {f | SparseEquation 3 f ∧ V ≤ LinearMap.ker f}
  obtain ⟨S,_,hR,_,equations,h₁,h₂⟩ := sparseRepair V U 3 F hU fun _ hf ↦ hf
  have cov : Covers 3 V (pin U S) := fun f s h ↦ equations f ⟨s,h⟩
  have cost : distance V (pin U S) ≤ 4 * a := by
    rw [distance_eq_max_deficit] at ha ⊢
    omega
  refine ⟨pin U S,hR,cost,fun c hc ↦ cov.triangle (sums c hc),?_⟩
  intro T
  have := link T
  have := cutOrder_le_add_two_mul_distance V (pin U S) T
  omega

end GroupOptimization.GeneralDeltaIP.Mark
