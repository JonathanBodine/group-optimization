import GeneralDeltaChallenges.TrackLadder

/-! # Simultaneous monotonicity of finitely many orders -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def signed (b : Bool) (x : I → ℤ) : I → ℤ := fun i ↦ if b then -x i else x i

def consistent (x : K → I → ℤ) (D : Set I) :=
  ∀ a b, aligned (x a) (x b) D

def oriented (x : K → I → ℤ) (D : Set I) :=
  ∃ s : K → Bool, ∀ a b, together (signed (s a) (x a)) (signed (s b) (x b)) D

def active (x : K → I → ℤ) (D : Set I) := {a | ∃ i ∈ D, ∃ j ∈ D, x a i ≠ x a j}

def SplitSign : Prop :=
  ∀ {I : Type} (f g z : I → ℤ) (D : Set I),
    together z f D → together z g D → aligned f g D → ¬together f g D →
    ∃ c : ℤ, ∀ i ∈ D, ∀ j ∈ D, (z i < c ∧ z j < c) ∨ (c < z i ∧ c < z j) → f i = f j

def ThreePieces : Prop :=
  ∀ {K I : Type} (x : K → I → ℤ) (D : Set I), consistent x D → ¬oriented x D →
    ∃ p : I → Fin 3, ∀ i, active x {u ∈ D | p u = i} ⊂ active x D

def Subdivide : Prop :=
  ∀ {K I : Type} [Fintype K] (x : K → I → ℤ) (D : Set I), consistent x D →
    ∃ p : I → Fin (3^Fintype.card K), ∀ i, oriented x {u ∈ D | p u = i}

def Arrange : Prop :=
  ∀ {K I : Type} [Fintype K] [Fintype I] (x : K → I → ℤ) (D : Set I),
    oriented x D →
    ∃ (f : I → ℕ), Injective f ∧ ∀ a, aligned f (x a) D

end GroupOptimization.GeneralDeltaIP.Track
