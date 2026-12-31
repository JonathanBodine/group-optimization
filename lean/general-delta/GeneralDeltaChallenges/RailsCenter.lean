import GeneralDeltaChallenges.RailsOrder

/-! # Centering both lists by three row corrections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rails

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

def transform (rev : Bool) (i : Fin m) := if rev then i.rev else i

def sampleRow {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool) (i : Fin m) :=
  p.row (transform rev i)

def sampleCol {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool) (i : Fin m) :=
  ends p.gaps (transform rev i)

def eraser {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool) :=
  if rev then p.low else p.high

def firstTail {P : J → Bits (Rim n)} (p : Pattern P h m) :=
  p.first.below - p.first.above

structure Centered {P : J → Bits (Rim n)} (p : Pattern P h m) (rev : Bool)
    (Q : J → Bits (Rim n)) : Prop where
  first : board Q p.first.row p.first.col 0 Laminar.triple (firstTail p)
  second : board Q (single (sampleRow p rev)) (sampleCol p rev) 0
    (fun _ ↦ p.diag - eraser p rev) (fun _ ↦ p.low - p.high)
  vertical : ∀ i j a b, Q (p.first.row i a) (ends p.gaps j b) = 0
  horizontal : ∀ i j a, Q (p.row i) (p.first.col j a) = 0

def Center : Prop :=
  ∀ {J : Type} [Fintype J] {n h m : ℕ} {P : J → Bits (Rim n)} (p : Pattern P h m)
    (rev : Bool), 2 ≤ m → ∃ Q, Centered p rev Q ∧ Laminar.edit P Q Set.univ 3

end GroupOptimization.GeneralDeltaIP.Rails
