import GeneralDeltaChallenges.WingChart

/-! # Two live classes and zero-column paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

/-- On the cleared space each of I and J has a common reading.
These readings attain all pairs and the rest of D reads zero. -/
structure Classes (P : Chart U D) (I J : Set ι) : Prop where
  left : I ⊆ D
  right : J ⊆ D
  disjoint : Disjoint I J
  first : I.Nonempty
  second : J.Nonempty
  values : ∀ x ∈ P.space, ∃ a b : ZMod 2,
    ∀ i ∈ D, x i = if i ∈ I then a else if i ∈ J then b else 0
  attain : ∀ a b : ZMod 2, ∃ x ∈ P.space, (∀ i ∈ I, x i = a) ∧ (∀ j ∈ J, x j = b)

def Hits (P : Chart U D) (i : ι) (J : Set ι) : Prop := ∃ j ∈ J, P.row i j = 1

def Mixed (P : Chart U D) (i : ι) (I : Set ι) : Prop :=
  ∃ j ∈ I, ∃ k ∈ I, P.row i j ≠ P.row i k

/-- A step uses a zero column shared by consecutive private rows. -/
def Step (P : Chart U D) (I J : Set ι) (i j : ι) : Prop :=
  i ∈ P.slots ∧ j ∈ P.slots ∧ ∃ e ∈ D, e ∉ I ∧ e ∉ J ∧
    P.row i e = 1 ∧ P.row j e = 1

def Source (P : Chart U D) (I J : Set ι) (i : ι) : Prop :=
  ∃ j ∈ P.slots, Mixed P j I ∧ Relation.ReflTransGen (Step P I J) j i

def Unexposed (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι) : Prop :=
  ∀ P : Chart B X, ¬ Shows P.space X X

def HasClasses : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
    (P : Chart B X), cutOrder B X = 2 → ¬ Shows P.space X X →
      ∃ I J, Classes P I J

def NoMixed : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
    (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
      Classes P I J → ∀ i ∈ P.slots, Mixed P i I → ¬ Hits P i J

def NoPath : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
    (P : Chart B X) (I J : Set ι), cutOrder B X = 2 → Unexposed B X →
      Classes P I J → ∀ i ∈ P.slots, Source P I J i → ¬ Hits P i J

def Singleton : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : Submodule (ZMod 2) (ι → ZMod 2)) (X : Set ι)
    (P : Chart B X) (I J : Set ι), ThreeConnected B → cutOrder B X = 2 →
      Unexposed B X → Classes P I J → Nat.card I ≤ 1

end GroupOptimization.GeneralDeltaIP.Wing
