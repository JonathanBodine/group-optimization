import GeneralDeltaChallenges.Paper6ArityTheorem
import GeneralDeltaIP.Paper6.ArityDenseResults
import GeneralDeltaIP.Paper6.AritySparse
import GeneralDeltaIP.Paper6.ArityArchive
import GeneralDeltaIP.Paper6.ChartsBoth

/-! # Theorem 6.3, exact arity reduction and negative-cycle minor spectrum -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

theorem arityReduction : ArityReduction :=
  ⟨Splice.denseInput,Splice.sparseInput,Explicit.completeCode,Explicit.chartCode,Charts.both,
    Splice.simultaneous,Splice.componentwise⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
