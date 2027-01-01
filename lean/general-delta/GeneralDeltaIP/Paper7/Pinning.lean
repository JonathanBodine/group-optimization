import GeneralDeltaChallenges.Paper7Pinning
import GeneralDeltaIP.MixedSplitting.Results
import GeneralDeltaIP.Cap.Duality

/-! # Lemma 7.7 from the private-block pinning theorem -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

theorem zeroPinning : ZeroPinning := by
  intro r p
  obtain ⟨k,pin⟩ := Flow.wingPin p r
  refine ⟨k,?_⟩
  intro N h t I _ M P blocks cycles hm hp words
  obtain ⟨S,size,cap⟩ := pin M P blocks cycles hm hp words
  refine ⟨S,size,?_⟩
  rw [Cap.rho_dual]
  exact cap.antisymm (Cap.rho_pos _)

end GroupOptimization.GeneralDeltaIP.Paper.S7
