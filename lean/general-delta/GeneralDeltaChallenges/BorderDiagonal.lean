import GeneralDeltaChallenges.BorderChart

/-! # A diagonal and its border products -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def independent (A : Chart R C S T) (p : I → R) (q : I → C) :=
  ∀ i j, A.entry (p i) (q j) = if i = j then 1 else 0

def outer (A : Chart R C S T) (i : R) (j : C) : Bits (T × S) :=
  fun z ↦ A.feed j z.1 * A.out i z.2

def Diagonal : Prop :=
  ∀ {I R C S T : Type} [Fintype I] (A : Chart R C S T) (p : I → R) (q : I → C),
    valid A → independent A p q → LinearIndependent (ZMod 2) (fun i ↦ outer A (p i) (q i))

def Blocks : Prop :=
  ∀ {I R C S T : Type} [Fintype I] [Fintype S] [Fintype T] (A : Chart R C S T)
    (M : I → Set R) (N : I → Set C), valid A →
    (∀ i, ∃ r ∈ M i, ∃ c ∈ N i, A.entry r c = 1) →
    (∀ i j, i ≠ j → ∀ r ∈ M i, ∀ c ∈ N j, A.entry r c = 0) →
    Fintype.card I ≤ Fintype.card S * Fintype.card T

def supportAt (A : Chart R C S T) (d : Bits T) (i : R) :=
  {j | A.feed j = d ∧ A.entry i j = 1}

def Ferrers : Prop :=
  ∀ {R C S T : Type} (A : Chart R C S T) (d : Bits T) (i j : R), valid A →
    A.out i = A.out j →
    supportAt A d i ⊆ supportAt A d j ∨ supportAt A d j ⊆ supportAt A d i

end GroupOptimization.GeneralDeltaIP.Border
