import GeneralDeltaChallenges.RepairFinish
import GeneralDeltaIP.CliqueRepair.Parity

/-! # Restoring even marks inside a pair-generated extension -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations

theorem evenExtension : EvenExtension := by
  intro E M _ _ T W sub even gen
  refine ⟨Parity.evenPart W,?_,inf_le_left,?_,Parity.pairGen gen⟩
  · exact fun x hx ↦ ⟨sub hx,LinearMap.mem_ker.mpr (even x hx)⟩
  exact fun _ hx ↦ LinearMap.mem_ker.mp hx.2

end GroupOptimization.GeneralDeltaIP.PairRepair
