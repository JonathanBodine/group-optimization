import GeneralDeltaChallenges.SignalCopy

/-! # Moving an ordered list of stored values to the left -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed

variable {I J K L R C S T E F V W : Type} {P : Data R C S T}
    {a b k m n r s t h d l : ℕ}

def along [Fintype T] (P : Data (Fin n) C S T) (o : Offset (Fin n) T) :=
  ∀ i j : Fin n, i.val+1 = j.val → linked P o i j

def Slide : Prop :=
  ∀ {C S T : Type} [Fintype T] {n : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T),
    along P o → ∀ i j, i ≤ j → ∃ f, executable P o f ∧ f i = j ∧
      ∀ u, u < i ∨ j < u → f u = u

def Pack : Prop :=
  ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T)
    (h : k ≤ n) (e : Fin k → Fin n), along P o → StrictMono e →
    ∃ f, executable P o f ∧ ∀ i, f (Fin.castLE h i) = e i

def through (p q : I → R) : Rule R T := fun _ _ a b ↦ ∀ i, a (p i) = b (q i)

def Bridge : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    {I : Type} (p q r : I → R) (f g : R → R), executable P o f → executable P o g →
    (∀ i, f (r i) = p i) → (∀ i, g (r i) = q i) → ((Set.range r)ᶜ).Nonempty →
    realizes P o (through p q) true

def Route : Prop :=
  ∀ {C S T : Type} [Fintype T] {n k : ℕ} (P : Data (Fin n) C S T) (o : Offset (Fin n) T)
    (p q : Fin k → Fin n), along P o → k < n → StrictMono p → StrictMono q →
    realizes P o (through p q) true

end GroupOptimization.GeneralDeltaIP.Signal
