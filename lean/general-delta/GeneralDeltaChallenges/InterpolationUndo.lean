import GeneralDeltaChallenges.InterpolationPetals

/-! # Reversing one or two pivots in a binary chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

def undo (v : J → Bits J) (D R X : Set J) (n : ℕ) :=
  (∃ i ∈ X, ∃ a ∈ R \ D, v i a = 1 ∧
     n < {j ∈ X | v j a = 0}.ncard) ∨
  (∃ i ∈ X, ∃ j ∈ X, ∃ a ∈ R \ D, ∃ b ∈ R \ D,
    v i a = 1 ∧ v i b = 0 ∧ v j a = 0 ∧ v j b = 1 ∧
    n < {l ∈ X | v l a = 1 ∧ v l b = 1}.ncard)

def FindUndo : Prop :=
  ∀ {J : Type} [Fintype J] (v : J → Bits J) (D R X : Set J) (n : ℕ),
    X ⊆ D \ R → (∀ i ∈ X, ∃ a ∈ R \ D, v i a ≠ 0) →
    (∀ i ∈ X, ∀ j ∈ X, (∀ a ∈ R \ D, v i a = v j a) → i = j) →
    3*n+3 < X.ncard → undo v D R X n

def Between (D R B : Set J) :=
  D ∩ R ⊆ B ∧ B ⊆ D ∪ R ∧ (B \ R).ncard < (D \ R).ncard

structure UndoData (W : Space J) (v : J → Bits J) (D R X : Set J)
    (n : ℕ) (i j : J) (B L : Set J) (v' : J → Bits J) : Prop where
  left : i ∈ X
  right : j ∈ X
  middle : Between D R B
  base : IdentityRows W B v'
  keeps : D \ {i,j} ⊆ B
  sub : L ⊆ X
  retained : L ⊆ D \ {i,j}
  many : n < L.ncard
  common : ∀ l ∈ L, v' l = v l + (v i + v j)
  change : ∀ l ∈ D \ {i,j}, v' l - v l ∈ Submodule.span (ZMod 2) {v i,v j}

def MakeUndo : Prop :=
  ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R X : Set J) (n : ℕ),
    IdentityRows W D v → X ⊆ D \ R → undo v D R X n →
    ∃ i j B L v', UndoData W v D R X n i j B L v'

def Undo : Prop :=
  ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R X : Set J) (n : ℕ),
    IdentityRows W D v → chart W R → X ⊆ D \ R → 3*n+3 < X.ncard →
    ∃ i j B L v', UndoData W v D R X n i j B L v'

def BasisMove : Prop :=
  ∀ {J : Type} [Fintype J] (W : Space J) (v : J → Bits J) (D R : Set J),
    IdentityRows W D v → chart W R → (D \ R).Nonempty →
    ∃ i ∈ D \ R, ∃ B v', Between D R B ∧ IdentityRows W B v' ∧
      D \ {i} ⊆ B ∧ ∀ l ∈ D \ {i}, v' l - v l ∈ Submodule.span (ZMod 2) {v i}

end GroupOptimization.GeneralDeltaIP.Interpolation
