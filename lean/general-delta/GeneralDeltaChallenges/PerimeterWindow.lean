import GeneralDeltaChallenges.PerimeterLocal

/-! # The exact central window, including odd wall heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

open Replication PotentialTable TableRegion

variable {F H : Type} {T : Relations.Rel F (Mark D)} {q : F → H} {B' : Set (Site r)}

/-- Both axes are scaled by 1000, retaining the half-integral center exactly. -/
def window (r : ℕ) :=
  {P : Site r | close r (1000 * col P) (1000 * r) ∧ close r (1000 * row P) (500 * r)}

def InWindow : Prop := ∀ r, window r ⊆ middle r

def WindowBound : Prop :=
  ∀ {F H : Type} (r k : ℕ) (D : Link r → ℕ) (T : Relations.Rel F (Mark D))
    (q : F → H) (B : Set (Site r)), LocalParts D T q B k →
    ∀ j, (∃ P ∈ window r, P ∉ B ∧ Active D T q j P) →
      ∀ P Q, P ∉ B → Q ∉ B → Active D T q j P → Active D T q j Q → far k P Q

end GroupOptimization.GeneralDeltaIP.Perimeter
