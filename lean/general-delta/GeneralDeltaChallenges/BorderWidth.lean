import GeneralDeltaChallenges.BorderFrame

/-! # Restoring the terminal columns after bounding an identity chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def PadZero : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A : Set I),
    (∀ x ∈ U, zeroOn A x) → linearWidth U ≤ linearWidth (project U Aᶜ)

def RestoreWidth : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A B : Set I),
    B ⊆ A → linearWidth U ≤ linearWidth (project (center U B) Aᶜ) + 2*A.ncard

def RemoveBorder : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A D B : Set I) (v : I → Bits I),
    Frame U A D B v →
    ∃ p : (↥D ⊕ ↥((D ∪ A)ᶜ : Set I)) ≃ ↥(Aᶜ : Set I),
      normalized (present A D B v) = copies (project (center U B) Aᶜ) p

def ChartWidth : Prop :=
  ∀ {I : Type} [Fintype I] (U : Space I) (A D B : Set I) (v : I → Bits I),
    Frame U A D B v → linearWidth U ≤ linearWidth (normalized (present A D B v)) + 2*A.ncard

end GroupOptimization.GeneralDeltaIP.Border
