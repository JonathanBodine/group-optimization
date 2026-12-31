import GeneralDeltaChallenges.TrackGuard
import GeneralDeltaIP.TrackSteer.Results
import GeneralDeltaIP.TrackMesh.Results

/-! # Steering slots while keeping all four sides at ground -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

private theorem peripheral {J : Type} [Fintype J] {m n : ℕ} {f : ℕ → ℕ → ℕ}
    (bands : Bands m n (2 * Fintype.card J) f) {x y : ℕ} (hx : x ≤ m) (hy : y ≤ n)
    (edge : Periphery m n 0 (x,y)) : safeLabel (J := J) n (f x y) y = none := by
  unfold safeLabel
  split
  · rename_i below
    simp only [Periphery,Nat.add_zero] at edge
    rcases edge with left|right|bottom|top
    · obtain ⟨u,hu,first⟩ := bands.full 0 (Nat.zero_le _) y hy
      have low := bands.mono x hx u hu y hy (by omega)
      rw [show f x y = 0 by omega]
      simp [bridgeTo]
    · obtain ⟨u,hu,last⟩ := bands.full _ le_rfl y hy
      have high := bands.mono u hu x hx y hy (by omega)
      rw [bridgeTo,dite_eq_right (by omega)]
    · simp [bridgeTo,show y = 0 by omega]
    exact (below.not_ge top).elim
  rfl

theorem groundLanes_of_safe (safe : SafeTeeth) : GroundLanes := by
  intro E V R J _ _ a z m n S x g u v hn hm bounds spaced placed
  obtain ⟨F,mesh,fixed,move,guarded⟩ := placed
  have target (i : R) : 2 * Fintype.card J ≤ u i ∧ u i + 2 * Fintype.card J ≤ m ∧
      v i ≤ n ∧ lane (g i) < 2 * Fintype.card J := by
    refine ⟨(bounds i).1,(bounds i).2.1,(bounds i).2.2.2.le,?_⟩
    unfold lane
    have := ((Fintype.equivFin J) (g i)).isLt
    omega
  obtain ⟨f,bands,hit⟩ := steer m n (2 * Fintype.card J) u v (fun i ↦ lane (g i)) hm
    target (by rw [show 2 * (2 * Fintype.card J) = 4 * Fintype.card J by omega]; exact spaced)
  let label (s : ℕ × ℕ) : Option J := safeLabel n (f s.1 s.2) s.2
  refine ⟨label ∘ F (fun _ ↦ false),?_⟩
  intro b
  have small := coarsen a z m n _ _ _ f (mesh b) bands
  obtain ⟨star,ends⟩ := safe (J := J) a z n _ _ small hn
  refine ⟨label ∘ F b,star,?_,fun y hy ↦ congrArg label (fixed b y hy),?_⟩
  · intro y hy
    exact peripheral bands ((mesh b).bound y).1 ((mesh b).bound y).2 (guarded b y hy)
  intro i
  have atLane := ends (g i) (v i) (bounds i).2.2.1 (bounds i).2.2.2
  rw [Function.comp_apply,move]
  cases bit : b i
  · simpa only [label,Bool.false_eq_true,↓reduceIte,(hit i).2] using atLane.2
  · simpa only [label,↓reduceIte,Nat.add_zero,(hit i).1] using atLane.1

end GroupOptimization.GeneralDeltaIP.Tracks
