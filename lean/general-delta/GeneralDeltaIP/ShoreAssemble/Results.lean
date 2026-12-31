import GeneralDeltaChallenges.ShoreAttempt
import GeneralDeltaIP.ShoreKeys.Results
import GeneralDeltaIP.ShorePosition.Results
import GeneralDeltaIP.ShorePrivate.Results
import GeneralDeltaIP.ShorePorts.Results
import GeneralDeltaIP.PortNumbered.Results

namespace GroupOptimization.GeneralDeltaIP.Shore

open PortMap GroupSFM GroupSFM.Machine

theorem assemblePanel : Assemble := by
  intro Ω E n S p D e masks blocks eq bound
  have small (i j) : p i j ≤ n i :=
    (bound i j).trans (by simpa using Finset.card_le_univ (S i j))
  obtain ⟨f,ρ,limit,rows⟩ := keys (D := D) blocks small
  have mat := privateCode (D := D) masks blocks eq rows
  obtain ⟨sendCode, receiveCode⟩ := toPortsOf position (D := D) masks blocks eq
  exact ⟨f, fun i ↦ panel (D i) (ports (n i)) (e i) (ρ i),
    (masks.len.mul (Run.const E 3)).both (mat.both (sendCode.both receiveCode)),
    fun i ↦ ⟨limit i, numbered _ _ _⟩⟩

end GroupOptimization.GeneralDeltaIP.Shore
