import GeneralDeltaIP.PairDualBound.Results
import GeneralDeltaIP.PairDualPad.Results
import GeneralDeltaIP.MatesEndpoint.Results

/-! # Bounded length in the matching outcome -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

theorem matched : Matched := by
  intro h k
  obtain ⟨r,small⟩ := endpointBound (S := Fin h) (T := Fin h) (max k (2 ^ (k * 2)))
  refine ⟨r,?_⟩
  rintro n P pathP good ⟨M,few,size⟩
  apply small P (opposite M) pathP good
  · rw [oppositeBreaks]
    exact few.trans (le_max_left _ _)
  exact (discrepancyBound P M pathP).trans ((Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right 2 size)).trans (le_max_right _ _))

theorem fromPairs : FromPairs := by
  intro uniform h
  obtain ⟨k,pairs⟩ := uniform h
  obtain ⟨r,small⟩ := matched h k
  refine ⟨r,?_⟩
  intro n S T _ _ P hs ht pathP good
  obtain ⟨Q,inc,ad⟩ := padData P hs ht pathP good
  exact small Q inc ad (pairs Q inc ad)

end GroupOptimization.GeneralDeltaIP.PairDual
