import GeneralDeltaChallenges.TrackSigns

/-! # Grouping simultaneously by the cuts on each pair of coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def cell (p : I → L) (l : L) : Set I := {i | p i = l}

def pool (k d : ℕ) := (4^k)^(d*d) * 3^d

def Separate : Prop :=
  ∀ {P Q : Type} [LinearOrder P] [LinearOrder Q] [Fintype P] [Fintype Q]
    (A : Set P) (B : Set Q) (k : ℕ), A.ncard + B.ncard ≤ k →
    ∃ c : P → Q → Fin (4^k), ∀ p q u v, c p q = c u v →
      sameSide A p u ∧ sameSide B q v

def GroupAll : Prop :=
  ∀ {K I : Type} [Fintype K] (x : K → I → ℤ) (k : ℕ),
    (∀ a b, ∃ c : I → Fin (4^k), ∀ j, aligned (x a) (x b) (cell c j)) →
    ∃ c : I → Fin (pool k (Fintype.card K)), ∀ j, oriented x (cell c j)

end GroupOptimization.GeneralDeltaIP.Track
