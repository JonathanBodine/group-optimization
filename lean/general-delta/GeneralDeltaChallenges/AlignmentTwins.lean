import GeneralDeltaChallenges.AlignmentLocal

/-! # Replacing a site preserves its jump row on path columns -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Alignment

open Finset Function Filter
open scoped Classical

open Relations Border Timed GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def carried (A : Data R C S T) (c : C) :=
  ∃ p q, line A p q ∧ ∃ i, q i = c

def whole (A : Data R C S T) := ∀ c, carried A c

def Second : Prop :=
  ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
    ∀ c, carried A c → ∀ i, A.jump (p i) c = 1 →
      A.jump (p (i-1)) c = 1 ∨ A.jump (p (i+1)) c = 1

def Twins : Prop :=
  ∀ {R C S T : Type} (A : Data R C S T), Local A → ∀ p q, line A p q →
    ∀ r i, covers A q r i → ∀ c, carried A c → A.jump r c = A.jump (p i) c

def Neighbors : Prop :=
  ∀ {R C S T : Type} (A : Data R C S T), Local A → whole A → whole (reversed A) →
    ∀ p q u v, line A p q → line A u v → ∀ i j, A.jump (p i) = A.jump (u j) →
      A.jump (p (i+1)) = A.jump (u (j-1)) ∨ A.jump (p (i+1)) = A.jump (u (j+1))

def LocalTests : Prop := ContactBound → SingleTest →
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T), admissible A → Local A

end GroupOptimization.GeneralDeltaIP.Alignment
