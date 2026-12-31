import GeneralDeltaChallenges.PathTest

/-! # Computing a graph on the original ground set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def graph (a z : Fin n → Fin m) := Value.pair (.idx m) (.pair (points a) (points z))

def graphicAnswer (A : Matrix (Fin r) (Fin n) (ZMod 2)) (y : Value) :=
  (¬ IsGraphic (BinaryCode.space A) ∧ y = noResult) ∨
    ∃ (a z : Fin n → Fin ((BinaryCode.keys A).card + 1)),
      BinaryCode.space A = tension (ZMod 2) a z ∧ y = withResult (graph a z)

def Graphic : Prop :=
  ∃ (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (SignTable.source A) (graphicAnswer A)

end GroupOptimization.GeneralDeltaIP.PathTest
