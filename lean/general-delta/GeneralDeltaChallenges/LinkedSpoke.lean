import GeneralDeltaChallenges.LinkedRead

/-! # A spoked grid with an arbitrary subset of contact vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def zeroAtApex (x : Bits (Fin (n+1))) : Bits (Option (Fin (n+1))) :=
  fun a ↦ a.elim 0 x

def axle (j : M → Option (Fin (n+1))) (x : Bits (Grid.Vertex n)) : Bits M :=
  zeroAtApex (fun a ↦ x (a,0)) ∘ j

def spokeGrid (x : Bits (Grid.Vertex n)) : Bits (Fin (n+1) ⊕ Grid.Edge n) :=
  Sum.elim (fun a ↦ x (a,0)) (Grid.difference n x)

def pad [Fintype M] (j : M → Option (Fin (n+1))) (f : J → Bits M) (i : J) :=
  push j (f i) ∘ some

def PadTest : Prop :=
  ∀ {M J : Type} [Fintype M] {n : ℕ} (j : M → Option (Fin (n+1))) (f : J → Bits M),
    test f (axle j) spokeGrid = wheel (pad j f)

def Restore : Prop :=
  ∀ {M J : Type} [Fintype M] [Fintype J] {n k : ℕ}
    (j : M → Option (Fin (n+1))) (f : J → Bits M),
    Injective j → editRows (pad j f) Set.univ k → editRows f Set.univ (k+1)

def SpokeTables : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
    (T : Relations.Rel E M) (j : M → Option (Fin (n+1))), Injective j → freeInput T →
    limit T (axle j) spokeGrid k → tableCost (dual T) c

def SpokeRepair : Prop :=
  ∀ k : ℕ, ∃ e : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
    (T : Relations.Rel E M) (j : M → Option (Fin (n+1))), Injective j →
    translation T → freeInput T → limit T (axle j) spokeGrid k → repair (dual T) e

end GroupOptimization.GeneralDeltaIP.LinkedTest
