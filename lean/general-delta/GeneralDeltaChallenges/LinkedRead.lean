import GeneralDeltaChallenges.ExteriorRoute
import GeneralDeltaChallenges.SquareTestRank

/-! # Testing a free exterior against an actual graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def attachedTo (T : Relations.Rel E M) (r : X → Bits M) (g : X → Bits I)
    (z : {z : Bits E × X // Sum.elim z.1 (r z.2) ∈ T}) : Bits (E ⊕ I) :=
  Sum.elim z.val.1 (g z.val.2)

def test [Fintype M] (f : J → Bits M) (r : X → Bits M) (g : X → Bits I)
    (x : X) : Bits (J ⊕ I) := Sum.elim (fun j ↦ f j ⬝ᵥ r x) (g x)

def Observe : Prop :=
  ∀ {E M J I X : Type} [Fintype M] [Fintype J] (T : Relations.Rel E M)
    (r : X → Bits M) (g : X → Bits I) (D : Set E) (q : J → E) (f : J → Bits M),
    observe T D q = table f → extracts (attachedTo T r g) (test f r g)

def limit [Fintype E] [Fintype I] (T : Relations.Rel E M) (r : X → Bits M) (g : X → Bits I)
    (k : ℕ) := limited (attachedTo T r g) k

end GroupOptimization.GeneralDeltaIP.LinkedTest
