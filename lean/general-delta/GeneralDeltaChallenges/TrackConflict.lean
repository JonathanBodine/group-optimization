import GeneralDeltaChallenges.TrackRamsey

/-! # Two orders with and without reversals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def together [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I) :=
  ∀ i ∈ D, ∀ j ∈ D, x i < x j → y i ≤ y j

def apart [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I) :=
  ∀ i ∈ D, ∀ j ∈ D, x i < x j → y j ≤ y i

def aligned [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I) :=
  together x y D ∨ apart x y D

def box [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (t : (P × P) × Q × Q) :=
  {i | x i ∈ Set.Icc t.1.1 t.1.2 ∧ y i ∈ Set.Icc t.2.1 t.2.2}

abbrev conflict [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) :=
  {t : (P × P) × Q × Q // ¬aligned x y (box x y t)}

def region [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) :=
  Piercing.pair (fun t : conflict x y ↦ t.val.1.1) (fun t ↦ t.val.1.2)
    (fun t ↦ t.val.2.1) (fun t ↦ t.val.2.2)

def sameSide [LinearOrder P] (A : Set P) (u v : P) :=
  ∀ p ∈ A, (u ≤ p ↔ v ≤ p) ∧ (p ≤ u ↔ p ≤ v)

def Cuts [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (A : Set P) (B : Set Q) :=
  ∀ D : Set I, (∀ i ∈ D, ∀ j ∈ D, sameSide A (x i) (x j) ∧ sameSide B (y i) (y j)) →
    aligned x y D

def FindPair : Prop :=
  ∀ {I P Q : Type} [LinearOrder P] [LinearOrder Q] (x : I → P) (y : I → Q) (D : Set I),
    ¬aligned x y D → ∀ b : Bool, ∃ i ∈ D, ∃ j ∈ D, x i < x j ∧
      (if b then y j < y i else y i < y j)

def FromBudget : Prop :=
  ∀ {I P Q : Type} [Fintype I] [LinearOrder P] [LinearOrder Q] [Fintype P] [Fintype Q]
    (x : I → P) (y : I → Q) (k : ℕ), Piercing.budget (region x y) univ k →
    ∃ A B, A.ncard + B.ncard ≤ 8*k ∧ Cuts x y A B

end GroupOptimization.GeneralDeltaIP.Track
