import GeneralDeltaChallenges.CliqueUndo

/-! # Bounding the number of retained clique labels in one cell -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

def edgeRank (S : Set (Edge n)) := finrank (ZMod 2) (project (gradient n) S)

def limit (b : ℕ) := 2^(b+2)

def EitherSpans : Prop :=
  ∀ n (S : Set (Edge n)), edgeRank S = finrank (ZMod 2) (gradient n) ∨
    edgeRank Sᶜ = finrank (ZMod 2) (gradient n)

def CountEdges : Prop :=
  ∀ n (S : Set (Edge n)), S.ncard ≤ 2^(edgeRank S)

def MinorOrder : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
    Specified U q P → ∀ S, cutOrder (gradient n) (q ⁻¹' S) ≤ cutOrder U S

def LimitEdges : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
    Specified U q P → ∀ S b, cutOrder U S ≤ b+2 → b+2 < edgeRank (q ⁻¹' S)ᶜ →
      (Set.range q ∩ S).ncard ≤ limit b

def CellOrder : Prop :=
  ∀ {E C V : Type} [Fintype E] [Fintype V] (U W A : Space E)
    (tag : E → C) (f : Bits E →ₗ[ZMod 2] Bits V) (b : ℕ), W ≤ U → distance U W ≤ b →
    dual W = A ⊓ LinearMap.ker f → Pair.Cells A tag f →
    ∀ c, cutOrder U (tag ⁻¹' {c}) ≤ b+2

end GroupOptimization.GeneralDeltaIP.Clique
