import GeneralDeltaChallenges.AstraDiskLines
import GeneralDeltaIP.AstraDisk.Unique
import GeneralDeltaIP.ExchangeLine.Results
import GeneralDeltaIP.ConsoleSwap.Results

/-! # Claim D.40 and Lemma D.41. From finite segments to lines. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

theorem noExchange : NoExchange := by
  intro R C S T E _ _ _ A good p q line e x y le
  obtain ⟨k,avoid⟩ := Console.noSwap S T
  obtain ⟨d,n,l,r,xl,yr,room⟩ := Exchange.window k x y le
  obtain ⟨adm,road⟩ := Exchange.sectionLine A p q e good line d n
  exact ⟨d,n,l,r,xl,yr,fun i j u v ↦ avoid _ _ adm road l r i j u v room⟩

/-- This route uses the global finite-path bound. Any nonempty family
would already yield an induced line in its first component. -/
theorem lineClasses : LineClasses := by
  intro R C S T _ _ A good k p q lines _ _
  refine ⟨id,fun _ ↦ Equiv.refl _,fun _ ↦ Equiv.refl _,?_⟩
  intro i
  exact (noLine A good _ _ (lines i)).elim

end GroupOptimization.GeneralDeltaIP.Astra.Disk
