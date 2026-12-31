import GeneralDeltaIP.BalancedMatchings.Decode
import GeneralDeltaIP.BalancedMatchings.Encode
import GeneralDeltaIP.MarkedGraph.Results

/-!
# A bounded channel set meeting every marked balanced matching

The split graph satisfies the packing-gain implication by projection.
Forgetting the side of each deleted vertex cannot increase the bound.
A matching missing those channels would route through the remaining
graph with its full original gain.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open GainGraphs Finset

theorem balancedMatchings : BalancedMatchings := by
  classical
  intro q p hp
  obtain ⟨k, hit⟩ := Gain.markedGraph q p hp
  refine ⟨k, ?_⟩
  intro G _ _ size cop C V A _ _ P tag rule
  have null (Z : CyclePacking (P.graph tag)) (zero : Z.totalGain.1 = 0) :
      Z.totalGain.2 = 0 := by
    obtain ⟨S, valid, gain⟩ := Channels.decode Z
    rw [← gain, Prod.fst_sum] at zero
    rw [← gain, Prod.snd_sum]
    exact rule S valid zero
  obtain ⟨X, bound, _, _, quiet⟩ := hit size cop (P.graph tag) null
  refine ⟨X.image Channels.forget, card_image_le.trans bound, ?_⟩
  intro S valid mark
  by_contra! avoid
  obtain ⟨Z, gain⟩ := valid.route tag X avoid
  have zero := quiet Z
  rw [gain, Prod.snd_sum] at zero
  exact mark zero

end GroupOptimization.GeneralDeltaIP.Packing
