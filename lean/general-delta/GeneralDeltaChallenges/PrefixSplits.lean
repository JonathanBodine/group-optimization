import GeneralDeltaChallenges.LaminarSplits

/-! # Removing one position from a compatible split -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PrefixTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J K X Y E M F : Type} {d k m n p r s t l b : ℕ}

def compatible (x y : Bits I) :=
  ¬ ∀ a b : ZMod 2, ∃ i, x i = a ∧ y i = b

def family (A : Set (Bits I)) := ∀ x ∈ A, ∀ y ∈ A, compatible x y

def apart (x : Bits I) (u v : I) := x u ≠ x v

def change (x : Bits I) (u : I) : Bits I := fun i ↦ if i = u then x i + 1 else x i

def alone (x : Bits I) (u : I) := ∀ i, x i = x u → i = u

def thick (x : Bits I) := ∀ (u v : I), ∃ i, i ≠ u ∧ i ≠ v ∧ x i = x u

def witnessed (A : Set (Bits I)) (u v : I) :=
  ∃ x ∈ A, apart x u v ∧ thick x ∧ change x u ∈ A ∧ change x v ∈ A

def same (x y : Bits I) := ∀ i j, x i = x j ↔ y i = y j

def Separate : Prop :=
  ∀ {I : Type} (x y : Bits I) (u v : I),
    apart x u v → apart y u v → compatible x y → compatible (change x u) y →
    compatible (change x v) y → alone y u ∨ alone y v ∨ same x y

def Unique : Prop :=
  ∀ {I : Type} (x y : Bits I) (u v : I), same x y → thick x →
    (∃ w, x w ≠ x u) → x u = x v → compatible (change x u) (change y v) → u = v

def Touch : Prop :=
  ∀ {I : Type} (A : Set (Bits I)), family A → ∀ y ∈ A, ∀ u v i j,
    witnessed A u v → witnessed A i j → apart y u v → apart y i j →
    u = i ∨ u = j ∨ v = i ∨ v = j

def Two : Prop :=
  ∀ {n : ℕ} (A : Set (Bits (Fin (n+1)))), family A → ∀ y ∈ A,
    {i : Fin n | witnessed A i.castSucc i.succ ∧ apart y i.castSucc i.succ}.ncard ≤ 2

end GroupOptimization.GeneralDeltaIP.PrefixTest
