import GeneralDeltaChallenges.RepairThree

/-! # Minimal use of pins on a specified shore -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L Q : Space I} {A B C D F G K O P S T : Set I}
    {x y z : Bits I} {m n r s t : ℕ}

def fixed (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I) :=
  H ⊆ K ∧ Disjoint D K ∧ Three (center (center U H) D) O ∧
    finrank (ZMod 2) (center (center U H) D) = u

def release (W : Space I) (D : Set I) (d : I) (x : Bits I) :=
  x ∈ W ∧ ∀ i ∈ D, x i = if i = d then 1 else 0

structure FewPins (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I) : Prop where
  valid : fixed U O K u H D
  best : ∀ H' D', fixed U O K u H' D' → D.ncard ≤ D'.ncard

def ReducePins : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ), rankAt U O 0 u →
    ∃ H D, FewPins U O K u H D

def FreePins : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
    FewPins U O K u H D → onto (center U H) D

def ExchangeSection : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
    FewPins U O K u H D → ∀ d ∈ D, ∀ e ∈ K,
    let Z := center (center (center U H) (D \ {d})) {e}
    finrank (ZMod 2) Z = u → ¬Three Z O

def agrees (Y : Space I) (B : Set I) (x : Bits I) :=
  ∃ y ∈ Y, ∀ i ∈ B, x i = y i

def Exceptional (Y : Space I) (O : Set I) (B : Fin 3 → Set I) (x : Bits I) :=
  ¬ agrees Y (O \ ⋃ i, B i) x

def Votes : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
    FewPins U O K u H D → let W := center U H
    let Y := center W D
    ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
    ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
    ∀ e ∈ K, ∃ i j, i ≠ j ∧ agrees Y (insert e (B i)) x ∧ agrees Y (insert e (B j)) x

def CompareReleases : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (O K : Set I) (u : ℕ) (H D : Set I),
    FewPins U O K u H D → let W := center U H
    let Y := center W D
    ∀ B, lists Y O B → (∀ i, chart Y (B i)) →
    ∀ d ∈ D, ∀ x, release W D d x → Exceptional Y O B x →
    ∀ f ∈ D, ∀ z, release W D f z → Exceptional Y O B z →
    (∀ i ∈ ⋃ j, B j, x i = z i) → ∀ e ∈ K, x e = z e

end GroupOptimization.GeneralDeltaIP.PairRepair
