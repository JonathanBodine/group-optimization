import GeneralDeltaChallenges.SignalAtoms

/-! # Copying values along links in either direction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def linked [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (i j : R) :=
  ∃ c, ∀ x z a, value P o x z a c = 0 ↔ a i = a j

def overwrite (i j : R) : R → R := fun r ↦ if r = i then j else r

def executable [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (f : R → R) :=
  realizes P o (fun _ _ a b ↦ b = a ∘ f) false ∧
  realizes P o (fun _ _ a b ↦ a = b ∘ f) false

def Copy : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (i j : R), i ≠ j → linked P o i j → executable P o (overwrite i j)

def Identity : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T), executable P o id

def Combine : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (f g : R → R), executable P o f → executable P o g → executable P o (f ∘ g)

end GroupOptimization.GeneralDeltaIP.Signal
