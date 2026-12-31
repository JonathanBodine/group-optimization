import GeneralDeltaChallenges.PerimeterWindow

/-! # The first diameter conclusion in the precise source window -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem inWindow : InWindow := by
  intro r P bound
  left
  change Tracks.inside P (r/4)
  change Tracks.close r (1000 * Tracks.col P) (1000 * r) ∧
    Tracks.close r (1000 * Tracks.row P) (500 * r) at bound
  unfold Tracks.inside Tracks.close at *
  omega

theorem windowBound : WindowBound := by
  rintro F H r k D T q B parts j ⟨P,mem,hP,active⟩
  exact parts.2 j ⟨P,inWindow _ mem,hP,active⟩

end GroupOptimization.GeneralDeltaIP.Perimeter
