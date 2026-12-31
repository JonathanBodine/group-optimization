import GeneralDeltaChallenges.TransferSlots
import GeneralDeltaIP.ConsoleKit.Results

/-! # Accessing a slot through a terminal of the same parity -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

theorem access : Access := by
  intro n C S T _ P o h u i j relays terminal matchParity
  constructor
  · apply Console.weaken (Console.seq (relays j i) terminal.load)
    rintro x z a b ⟨c, ⟨_, kept, sent, unchanged⟩, loaded, same⟩
    refine ⟨?_, (congrFun same j).trans kept, ?_⟩
    · simp [loaded, sent, matchParity, CharTwo.add_self_eq_zero]
    · intro t outside
      exact (congrFun same t).trans (unchanged t (fun e ↦ outside (Or.symm e)))
  · apply Console.weaken (Console.seq terminal.read (relays i j))
    rintro x z a b ⟨c, ⟨saved, got, off⟩, kept, _, sent, unchanged⟩
    refine ⟨kept.trans saved, ?_, ?_⟩
    · simp [sent, got, matchParity, CharTwo.add_self_eq_zero]
    · intro t outside
      apply (unchanged t outside).trans
      apply off
      unfold betweenSites at outside
      omega

end GroupOptimization.GeneralDeltaIP.Transfer
