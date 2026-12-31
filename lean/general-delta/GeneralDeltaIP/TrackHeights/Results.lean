import GeneralDeltaIP.TrackTents.Results
import GeneralDeltaChallenges.TrackFringe
import GeneralDeltaIP.TrackBand.Results
import GeneralDeltaIP.TrackOffset.Results

/-! # Local offsets place arbitrary separated pairs at distinct heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

theorem measuredHeights : MeasuredHeights := by
  intro R _ h m n p d u v size room deep sep
  obtain ⟨t,bound,gaps⟩ := offset (fun i ↦ v i / 8) d
  let b := peak h d
  let r (i) := 8 * (v i / 8 + t i) + 3 - v i
  have lim (i) : 0 < r i ∧ r i ≤ b := by
    have ht := bound i
    have le := Nat.mul_le_mul_right d size
    dsimp [r,b,peak]
    omega
  have swap : Spread v u (b+2) := fun i j h ↦ sep i j ⟨h.2,h.1⟩
  obtain ⟨f,slow,top,near,_⟩ := tents b v u r swap lim
  let c : R → Bool := fun _ ↦ true
  refine ⟨band p b (f c),fun i ↦ v i / 8 + t i - b,bandGrid n m p b _ room (slow c),⟨_,slow c,rfl⟩,?_,?_⟩
  · intro i j ne
    have ei : 8*(b+1) ≤ v i := (deep i).1
    have ej : 8*(b+1) ≤ v j := (deep j).1
    have g := gaps i j ne
    dsimp [Gap] at *
    omega
  intro i
  dsimp only
  have ei : 8*(b+1) ≤ v i ∧ v i + 8*(b+1) ≤ 8*p := deep i
  have ht := lim i
  dsimp [r] at ht
  refine ⟨by omega,by omega,?_⟩
  intro x y near
  have hi : f c (v i) (u i) = r i := top c i
  have sl := (slow c).2 y x (v i) (u i) ⟨near.2,near.1⟩
  dsimp [within,close] at near
  dsimp [close] at sl
  dsimp only [r] at hi
  unfold band
  omega

theorem heights : Heights := by
  intro R _ h m n p d u v size room deep sep
  obtain ⟨f,w,g,_,spaced,level⟩ := measuredHeights h m n p d u v size room deep sep
  exact ⟨f,w,g,spaced,level⟩

end GroupOptimization.GeneralDeltaIP.Tracks
