import GeneralDeltaChallenges.CliqueCellLimit

/-! # Refining a partition with pair-generated traces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C V : Type}

def Independent (A : Space E) (tag : E → C) :=
  ∀ S : Set C, ∀ x ∈ A, (tag ⁻¹' S).indicator x ∈ A

def Refines (t : E → V) (tag : E → C) := ∀ i j, t i = t j → tag i = tag j

def Parents [Fintype E] (U : Space E) {n : ℕ} (q : Edge n → E) (b : ℕ) :=
  ∃ (C M : Type) (_ : Fintype C) (_ : Fintype M) (tag : E → C)
    (A W : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧
    4 ≤ Fintype.card M ∧ Independent A tag ∧ Pair.Mapping A f ∧
    ∀ c, b+2 < edgeRank (q ⁻¹' (tag ⁻¹' {c}))ᶜ

def Triangle : Prop :=
  ∀ {E C M : Type} [Fintype E] [Fintype C] [Fintype M]
    (tag : E → C) (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    4 ≤ Fintype.card M → Independent A tag → Pair.Mapping A f →
    ∃ (J V : Type) (_ : Fintype J) (_ : Fintype V) (t : E → J)
      (B : Space E) (h : Bits E →ₗ[ZMod 2] Bits V),
      Refines t tag ∧ A ⊓ LinearMap.ker f = B ⊓ LinearMap.ker h ∧ Pair.Cells B t h

def ParentLimit : Prop :=
  Triangle → ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E)
    (P : Set E) (b : ℕ), Specified U q P → Parents U q b →
      Display U (Set.range q) b (limit b)

def Recover : Prop :=
  ∀ D b, 2 ≤ D → RepairAt D b → ∃ N : ℕ, ∀ {E : Type} [Fintype E]
    (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E), N ≤ n → WithCap D U →
    Specified U q P → Display U (Set.range q) (b+1) (limit b) → Parents U q b

def ParentRoute : Prop := Triangle → Recover → Covers

end GroupOptimization.GeneralDeltaIP.Clique
