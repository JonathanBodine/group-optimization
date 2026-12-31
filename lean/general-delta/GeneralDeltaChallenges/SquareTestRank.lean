import GeneralDeltaChallenges.SquareTestFaces
import GeneralDeltaChallenges.LaminarForbidden

/-! # Rank edits and the perimeter alternative -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def variation (f g : X → Bits E) (r : ℕ) :=
  ∃ W : Space E, finrank (ZMod 2) W ≤ r ∧ ∀ x, f x - g x ∈ W

def EditFlags : Prop :=
  ∀ {X E : Type} [Fintype E] (f g : X → Bits E) (k r : ℕ),
    limited f k → (∃ U : Space E, presents U g) → variation f g r →
    limited g (k+2*r)

def EditGrid : Prop :=
  ∀ {J : Type} [Fintype J] {n k r : ℕ} (P Q : J → Bits (Rim n)),
    limited (attached P) k → Laminar.edit P Q Set.univ r → limited (attached Q) (k+2*r)

def EditCost : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (P Q : J → Bits I)
    (a : Bits I →ₗ[ZMod 2] Bits K) (k r : ℕ), Laminar.edit P Q Set.univ r →
    editRows (a ∘ Q) Set.univ k → editRows (a ∘ P) Set.univ (k+r)

def Conflict : Prop :=
  ∀ k : ℕ, ∃ b h : ℕ, 2 ≤ h ∧ ∀ {J : Type} [Fintype J] {n : ℕ} (P : J → Bits (Rim n)),
    limited (attached P) k → Laminar.forbidden P h → changesAt (n := 4*n+3) P b

def PerimeterRoute : Prop := Conflict → Perimeter

end GroupOptimization.GeneralDeltaIP.SquareTest
