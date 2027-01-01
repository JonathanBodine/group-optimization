import GeneralDeltaIP.Paper6.ArityHighCode
import GeneralDeltaIP.Paper6.RawResults

/-! # Computing the full arity reduction at all arities -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

theorem networkCode : NetworkCode :=
  networkCodeOf Program.highCode

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
