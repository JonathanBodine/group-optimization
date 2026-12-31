import GeneralDeltaChallenges.CliqueSpanning

/-! # Restoring a pin at bounded cost -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

def RepairAt (D b : ℕ) : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M]
    (L : Submodule ℚ (E → ℚ)) (B : Relations.Rel E M) (q : Arc M → E),
    rho L ≤ D → Potentials (modTwo L) B q → B.map (marks E M) = ⊤ →
    ∃ B' : Relations.Rel E M, B' ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) B' + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ B' ∧ PairGen (dual B')

def Improve (D b l N : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
    N ≤ n → WithCap D U → Specified U q P →
      Display U (Set.range q) (b+1) l → Display U (Set.range q) b l

def Reconstruction : Prop :=
  ∀ D b, 2 ≤ D → RepairAt D b → ∃ l N, 1 ≤ l ∧ Improve D b l N

def StartWithBudget : Prop := ∀ D b, RepairAt D b → StartAt D b

def Undo : Prop :=
  ∀ D b l N, 1 ≤ l → StartAt D b → Improve D b l N →
    ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
      1 ≤ n → N ≤ n → WithCap D U → Specified U q P → Display U (Set.range q) b l

def Restore : Prop := Reconstruction → Covers

end GroupOptimization.GeneralDeltaIP.Clique
