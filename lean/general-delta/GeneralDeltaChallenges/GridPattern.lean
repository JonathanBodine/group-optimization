import GeneralDeltaChallenges.GridResponses

/-! # Repeated incidence patterns on a set of row types -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {t : ℕ}

def pattern (H : E → Set (RowType t)) (Z : Set (RowType t)) (C : Set E) :=
  (fun e ↦ H e ∩ Z) '' C

def ConnectedEdges {T : Type} (F : Set (Set T)) : Prop :=
  ∀ A ⊂ ⋃₀ F, A.Nonempty → ∃ D ∈ F, (D ∩ A).Nonempty ∧ (D \ A).Nonempty

structure Repeated [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
    (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ) (F : Set (Set (RowType t))) : Prop where
  table : RowTable U X Y P t f w z H
  win : Window P Q (ordinary X Y P) W f z Z σ
  one : ∀ C ∈ Q, MinimalSum w W C
  same : ∀ C ∈ Q, pattern H Z C = F
  sums : FullSums w W Q
  connected : ConnectedEdges F

def PatternConnection : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
    (W C : Set E),
    RowTable U X Y P t f w z H → W ⊆ ordinary X Y P → C ∈ P →
      MinimalSum w W C → ConnectedEdges (pattern H (z '' W) C)

def GetRepeat : Prop :=
  ∀ t l : ℕ, 1 ≤ l → ∃ k : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P : Set (Set E)) (f : E → ℕ),
    BasisOrder U X Y P t f → k ≤ P.ncard →
    ∃ Q w z H W Z σ F, Q.ncard = l ∧ Repeated U X Y P Q t f w z H W Z σ F

def FewTypes : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (X Y : Set E) (P Q : Set (Set E)) (t : ℕ)
    (f : E → ℕ) (w : E → Bits E) (z : E → RowType t) (H : E → Set (RowType t))
    (W : Set E) (Z : Set (RowType t)) (σ : Set E → ℕ) (F : Set (Set (RowType t))),
    Repeated U X Y P Q t f w z H W Z σ F →
      Connects (center U (⋃₀ Q)) X Y (t - (⋃₀ F).ncard - 1)

end GroupOptimization.GeneralDeltaIP.Grid
