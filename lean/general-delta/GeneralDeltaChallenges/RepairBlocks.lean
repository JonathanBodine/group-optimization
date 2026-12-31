import GeneralDeltaChallenges.RepairCount

/-! # Pair blocks and the one-dimensional extension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def flag (A : Set I) : Bits I := A.indicator (fun _ ↦ 1)

def exterior (P : J → Set I) := (⋃ j, P j)ᶜ

def constantOn (P : J → Set I) (x : Bits I) :=
  ∀ j, ∀ a ∈ P j, ∀ b ∈ P j, x a = x b

structure Layout (O : Set I) (P : J → Set I) : Prop where
  apart : Pairwise (fun i j ↦ Disjoint (P i) (P j))
  pair : ∀ i, (P i ∩ O).ncard = 2

structure Blocks (U : Space I) (O : Set I) (P : J → Set I) : Prop extends Layout O P where
  missing : ∀ i, flag (P i) ∉ U
  doubles : ∀ i j, flag (P i) + flag (P j) ∈ U
  rigid : ∀ x ∈ center U (exterior P), constantOn P x

structure OpenBlocks (V : Space I) (O : Set I) (P : J → Set I) : Prop extends Layout O P where
  singles : ∀ i, flag (P i) ∈ V
  rigid : ∀ x ∈ center V (exterior P), constantOn P x

def AddFlag : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (O : Set I) (P : J → Set I),
    Blocks U O P → ∀ i, let V := U ⊔ Submodule.span (ZMod 2) {flag (P i)}
    OpenBlocks V O P ∧ finrank (ZMod 2) V = finrank (ZMod 2) U + 1

def singlePin (P D : Set I) := ∃ d ∈ D, d ∈ P ∧ ∀ e ∈ D, e ∈ P → e = d

def usable (P D B : Set I) := Disjoint P B ∧ singlePin P D

def budget (u : ℕ) := 3*u + 2^u + 2^(3*u)

def BlockCount : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (V : Space I) (O : Set I) (P : J → Set I),
    OpenBlocks V O P → ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
    let Y := center (center V H) D
    ∀ B, lists Y O B → (∀ i, chart Y (B i)) → (⋃ i, B i).ncard ≤ 3*u →
    {j | ¬usable (P j) D (⋃ i, B i)}.ncard ≤ budget u

def DropTwo : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (U V : Space I) (O : Set I) (P : J → Set I),
    Blocks U O P → OpenBlocks V O P → U ≤ V →
    finrank (ZMod 2) V = finrank (ZMod 2) U + 1 →
    ∀ (u : ℕ) (H D : Set I), FewPins V O (exterior P) u H D →
    let Y := center (center V H) D
    ∀ B, lists Y O B → ∀ a b, a ≠ b →
    usable (P a) D (⋃ i, B i) → usable (P b) D (⋃ i, B i) →
    ∃ Z, Section U Z ∧ Three Z O ∧ u+1 ≤ finrank (ZMod 2) Z

def blockNeed (n : ℕ) := budget (n+1) + 2

def BlockStep : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (U : Space I) (O : Set I) (P : J → Set I) (n : ℕ),
    Limit U O n → Blocks U O P → blockNeed n ≤ Fintype.card J →
    0 < n ∧ ∃ i, Limit (U ⊔ Submodule.span (ZMod 2) {flag (P i)}) O (n-1)

end GroupOptimization.GeneralDeltaIP.PairRepair
