import GeneralDeltaIP.Paper6.SignedComponent
import GeneralDeltaIP.PortMultiple.Results
import GeneralDeltaIP.Replication.Spectrum

/-! # The signed formula on the port output of every input component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Signed

open Matrix Polyhedra Finset Function Module Gain.Reading Stable.Clause Cap
open PortMinor Replication
open scoped Classical

theorem outputSpectrum : OutputSpectrum := by
  intro I Y _ _ _ E _ r m t c P C good li A e eq s B p h q
  have hli : LinearIndependent ℚ (overQ A).col := by
    change LinearIndependent ℚ (overQ A)ᵀ.row
    rw [← eq]
    exact li.map' (read ℚ e) (LinearMap.ker_eq_bot.mpr (read_injective e.surjective))
  have rowEq : rowSpace Aᵀ = copies (Display.space (compact P C)) e := by
    change Display.space (overQ A)ᵀ = _
    rw [← eq,Display.space,Display.space,copies,Submodule.map_span,← Set.range_comp]
    rfl
  rw [(multipleSpectra P C good li).2.1,← spectrum_copies e.surjective,← rowEq,
    componentSpectrum A s hli B p h q]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Signed
