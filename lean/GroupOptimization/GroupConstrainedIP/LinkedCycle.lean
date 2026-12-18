import GroupOptimization.WallBridge.Rotation
import Mathlib.Computability.Partrec

/-!
# Construction for Theorem 7.2 (Cycle of well-linked sets)
-/

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open BrambleWall

/-- Auxiliary construction for Theorem 7.2 (Cycle of well-linked sets). See CycleOfWellLinkedSets for the full statement. -/
theorem linkedCycleConstruction :
    ∃ threshold : ℕ × ℕ → ℕ, Computable threshold ∧
      (∃ h, ∀ w ℓ, threshold (w,ℓ) ≤ Elementary.tower h (ℓ*w)) ∧
      ∀ w ℓ : ℕ, 2 ≤ w → 2 ≤ ℓ → ∀ (V : Type) [Fintype V] [DecidableEq V]
        (D : Digraph V) (B : Finset (Finset V)),
        SimpleIsIntersectingBramble D B → SimpleHittingNumberGe B (threshold (w,ℓ)) →
        Nonempty (WallBridge.VertexCycle D w ℓ) := by
  obtain ⟨h,hc,_,wall⟩ := Wall.threshold.{0}
  refine ⟨fun s ↦ Elementary.tower h (s.2*s.1),
    (hc.comp (Primrec.nat_mul.comp Primrec.snd Primrec.fst)).to_comp,
    ⟨h,fun _ _ ↦ le_rfl⟩, ?_⟩
  intro w ℓ hw hl V _ _ D B hb ht
  have ge := hl.trans (Nat.le_mul_of_pos_right ℓ (show 0 < w by omega))
  obtain ⟨T⟩ := wall (ℓ*w) ge V D B hb ht
  exact ⟨WallBridge.Sector.rotation hw T hl⟩

end GroupConstrainedIP

end GroupOptimization
