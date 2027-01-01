import GeneralDeltaChallenges.AstraSystems
import GeneralDeltaIP.AstraBoxes.Theorem

/-! # Theorem C. The cap on the specified subspace suffices for box optimization. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Systems

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary DisplayTree Shore Terminals Circuits



theorem signedBox : SignedBox := by
  intro D g h q d b
  obtain ⟨a,x,y,solve⟩ := boxOptimization D g d b
  exact ⟨a,x,y,fun I _ _ _ _ _ _ _ _ _ _ cap group ↦
    solve I ⟨Cap.rho_le_iff.mp cap, group⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Systems
