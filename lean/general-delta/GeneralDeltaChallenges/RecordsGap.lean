import GeneralDeltaChallenges.RecordsSeries

/-! # Gaps away from the corners -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Records

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest

variable {I J K X Y E M F R C S T : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Gap (n : ℕ) := Fin 4 × Fin n

def tip (g : Gap n) (u : Bool) : Rim n :=
  slot g.1 (if u then g.2.succ else g.2.castSucc)

def side (i : Rim n) := (finProdFinEquiv.symm i : Fin 4 × Fin (n+1)).1
def pos (i : Rim n) := (finProdFinEquiv.symm i : Fin 4 × Fin (n+1)).2

def safe (h : ℕ) (i : Rim n) := h ≤ (pos i).val ∧ (pos i).val + h ≤ n

def corners (n h : ℕ) := {i : Rim n | ¬safe h i}

def meeting (B : Set (Rim n)) := {g : Gap n | ∃ u, tip g u ∈ B}

def neighbors (g : Gap n) := meeting (Set.range (tip g))

def diff (P : J → Bits (Rim n)) (j : J) : Bits (Gap n) :=
  fun g ↦ P j (tip g false) + P j (tip g true)

def Margins : Prop :=
  ∀ {n h : ℕ}, (corners n h).ncard ≤ 8*h

def Meetings : Prop :=
  ∀ {n : ℕ} (B : Set (Rim n)), (meeting B).ncard ≤ 2*B.ncard

def Neighbors : Prop :=
  ∀ {n : ℕ} (g : Gap n), (neighbors g).ncard ≤ 4

def GapCost : Prop :=
  ∀ {n k : ℕ} {J : Type} [Fintype J] (P : J → Bits (Rim n)),
    editRows (diff P) Set.univ k → changesAt (n := 4*n+3) P (k+4)

end GroupOptimization.GeneralDeltaIP.Records
