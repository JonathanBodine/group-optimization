import GeneralDeltaChallenges.TrackMobile
import GeneralDeltaIP.TrackSteer.Results
import GeneralDeltaIP.TrackMesh.Results
import GeneralDeltaIP.TrackTeeth.Results

/-! # Steering movable slots to their assigned lanes -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

theorem joinLanes : JoinLanes := by
  intro E V R J _ _ a z m n x g u v hn hm bounds spaced placed
  obtain ⟨F, mesh, fixed, move⟩ := placed
  have target (i : R) : 2 * Fintype.card J ≤ u i ∧ u i + 2 * Fintype.card J ≤ m ∧
      v i ≤ n ∧ lane (g i) < 2 * Fintype.card J := by
    refine ⟨(bounds i).1, (bounds i).2.1, (bounds i).2.2.2, ?_⟩
    unfold lane
    have lt := ((Fintype.equivFin J) (g i)).isLt
    omega
  obtain ⟨f, bands, hit⟩ := steer m n (2 * Fintype.card J) u v (fun i ↦ lane (g i)) hm
    target (by rw [show 2 * (2 * Fintype.card J) = 4 * Fintype.card J by omega]; exact spaced)
  let label (s : ℕ × ℕ) : Option J := bridgeTo (f s.1 s.2) s.2
  refine ⟨label ∘ F (fun _ ↦ false), ?_⟩
  intro b
  have small := coarsen a z m n _ _ _ f (mesh b) bands
  obtain ⟨star, ends⟩ := teeth (J := J) a z n _ _ small hn
  refine ⟨label ∘ F b, star, fun y hy ↦ congrArg label (fixed b y hy), ?_⟩
  intro i
  have atLane := ends (g i) (v i) (bounds i).2.2.1
  rw [Function.comp_apply, move]
  cases bit : b i
  · simpa only [label, Bool.false_eq_true, ↓reduceIte, (hit i).2] using atLane.2
  · simpa only [label, ↓reduceIte, Nat.add_zero, (hit i).1] using atLane.1

end GroupOptimization.GeneralDeltaIP.Tracks
