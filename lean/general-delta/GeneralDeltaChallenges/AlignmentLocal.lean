import GeneralDeltaChallenges.CrossLine

/-! # Contacts with an induced line in the jump matrix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Alignment

open Finset Function Filter
open scoped Classical

open Relations Border Timed GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

def short (A : Data R C S T) :=
  ∀ (p : ℤ → R) (q : ℤ → C), line A p q →
    ∀ c i j, A.jump (p i) c = 1 → A.jump (p j) c = 1 → |i-j| ≤ 1

def alone (A : Data R C S T) (p : ℤ → R) (c : C) (i : ℤ) :=
  ∀ j, A.jump (p j) c = 1 ↔ j = i

def covers (A : Data R C S T) (q : ℤ → C) (r : R) (i : ℤ) :=
  A.jump r (q (i-1)) = 1 ∧ A.jump r (q i) = 1

def force (A : Data R C S T) :=
  ∀ (p : ℤ → R) (q : ℤ → C), line A p q →
    ∀ c i, alone A p c i → ∀ r, A.jump r c = 1 → covers A q r i

structure Local (A : Data R C S T) : Prop where
  bound : short A
  across : short (reversed A)
  test : force A
  back : force (reversed A)

def ContactBound : Prop :=
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T),
    admissible A → short A

def SingleTest : Prop :=
  ∀ {R C S T : Type} [Fintype S] [Fintype T] (A : Data R C S T),
    admissible A → short A → short (reversed A) → force A

def ReverseLine : Prop :=
  ∀ {R C S T : Type} (A : Data R C S T) p q, line A p q →
    line (reversed A) q (fun i ↦ p (i+1))

def replace (p : ℤ → R) (i : ℤ) (r : R) := fun j ↦ if j = i then r else p j

def Substitute : Prop :=
  ∀ {R C S T : Type} (A : Data R C S T) p q, line A p q → short (reversed A) →
    ∀ r i, covers A q r i → line A (replace p i r) q ∧ ∀ j, covers A q r j → j = i

def NoSingleton : Prop :=
  ∀ {R C S T : Type} (A : Data R C S T), Local A →
    ∀ p q u v, line A p q → line A u v → ∀ b i, ¬alone A p (v b) i

end GroupOptimization.GeneralDeltaIP.Alignment
