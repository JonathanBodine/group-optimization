import GeneralDeltaIP.PortMultiple.Induction
import GeneralDeltaIP.PortExpose.Results

/-! # Substitution for arbitrary finite systems of disjoint private blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

theorem multiple : Multiple := multipleOf expose

theorem multipleSpectra : MultipleSpectra := multipleSpectraOf multiple

end GroupOptimization.GeneralDeltaIP.PortMinor
