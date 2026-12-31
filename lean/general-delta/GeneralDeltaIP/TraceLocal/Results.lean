import GeneralDeltaChallenges.TraceLocal
import GeneralDeltaIP.TraceLocal.Relabel
import GeneralDeltaIP.TraceLocal.Shore
import GeneralDeltaIP.Cost.Local

/-! # Local cost and comparison trace rank

Apply the optimal comparison estimate to the cut along the left
summand and transfer both sections back to their original labels.
-/

namespace GroupOptimization.GeneralDeltaIP.Trace

variable {X Y : Type} [Fintype X] [Fintype Y] {t b : ℕ}
variable {A : Side (ZMod 2) X (Fin t)} {B : Side (ZMod 2) Y (Fin t)}
variable {R : Side (ZMod 2) X (Fin b)} {S : Side (ZMod 2) Y (Fin b)}

theorem local_bounds (hR : Binary.Regular (glue R S))
    (hmin : Binary.codimSum (glue A B) (glue R S) = Binary.regularCost (glue A B))
    (hA : Binary.Regular A.space) :
    Binary.codimSum A.privateSpace R.privateSpace ≤ t ∧ b ≤ 4 * t := by
  have hp : Binary.Regular (Binary.project (glue A B) (Set.range Sum.inl)) := by
    rw [← Binary.regular_copies_equiv_iff (inlEquiv X Y),project_glue_inl]
    exact hA
  obtain ⟨hs,_,hb⟩ := Binary.local_cost_bounds hR hmin hp
  rw [← Binary.codimSum_equiv (inlEquiv X Y),section_glue_inl,section_glue_inl] at hs
  simpa only [cutOrder_glue,Nat.card_fin] using And.intro hs hb

theorem localBounds : LocalBounds :=
  fun _ _ _ _ ↦ local_bounds

end GroupOptimization.GeneralDeltaIP.Trace
