import GeneralDeltaChallenges.SignalAppend

/-! # Elementary increments and tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def free (D : Set R) : Rule R T := fun _ _ a b ↦ ∀ i ∉ D, b i = a i

def check [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (D : Set C) : Rule R T :=
  fun x z a b ↦ b = a ∧ ∀ c ∈ D, value P o x z a c = 0

def Free : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D : Set R) (r : Bool), (r = true → D.Nonempty) → realizes P o (free D) r

def Check : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D : Set C), D.Finite → realizes P o (check P o D) false

end GroupOptimization.GeneralDeltaIP.Signal
