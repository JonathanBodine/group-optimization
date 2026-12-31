import GeneralDeltaChallenges.TimedData

/-! # Obtaining admissible data from arbitrarily many copies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Timed

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def fromBand (B : Band I J S T) : Data I J S T :=
  ⟨B.upper,B.upper + B.lower,B.middle.out,B.middle.feed⟩

def enough (B : Band I J S T) :=
  ∀ k : ℕ, ∃ t ≥ k, valid (tile B t)

def Spread : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : I → ℤ) (y : J → ℤ),
    ∃ k : ℕ, ∀ t ≥ k, ∃ (u : I → Fin t) (v : J → Fin t), ∀ i j,
      (u i < v j ↔ x i < y j) ∧ (v j < u i ↔ y j ≤ x i)

def ReadBand : Prop :=
  ∀ {I J S T : Type} (B : Band I J S T), enough B → admissible (fromBand B)

def ReadPath : Prop :=
  ∀ {S T : Type} {d : ℕ} (B : Band (Fin (d+1)) (Fin d) S T),
    Jump.path B → path (fromBand B)

end GroupOptimization.GeneralDeltaIP.Timed
