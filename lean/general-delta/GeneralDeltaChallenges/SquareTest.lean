import GeneralDeltaChallenges.ReadoutFlags
import GeneralDeltaChallenges.CyclicRead
import GeneralDeltaChallenges.Grid

/-! # Perimeter and spoke tests on a square grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

abbrev Rim (n : ℕ) := Fin (4*(n+1))

def slot (a : Fin 4) (t : Fin (n+1)) : Rim n := finProdFinEquiv (a,t)

def edge (a : Fin 4) (t : Fin (n+1)) : Grid.Edge (n+1) :=
  ![Sum.inl (t,0), Sum.inr (Fin.last _,t),
    Sum.inl (t.rev,Fin.last _), Sum.inr (0,t.rev)] a

def cell (a : Fin 4) (t : Fin (n+1)) : Grid.Vertex n :=
  ![(t,0), (Fin.last _,t), (t.rev,Fin.last _), (0,t.rev)] a

def rimEdge (i : Rim n) : Grid.Edge (n+1) :=
  uncurry edge (finProdFinEquiv.symm i)

def rimCell (i : Rim n) : Grid.Vertex n :=
  uncurry cell (finProdFinEquiv.symm i)

def around (P : J → Bits (Rim n)) (x : Bits (Grid.Vertex (n+1))) :
    Bits (J ⊕ Grid.Edge (n+1)) :=
  let g := Grid.difference (n+1) x
  Sum.elim (fun j ↦ P j ⬝ᵥ (g ∘ rimEdge)) g

def wheel (M : J → Bits (Fin (n+1))) (x : Bits (Grid.Vertex n)) :
    Bits (J ⊕ Fin (n+1) ⊕ Grid.Edge n) :=
  let y := fun i ↦ x (i,0)
  Sum.elim (fun j ↦ M j ⬝ᵥ y) (Sum.elim y (Grid.difference n x))

def Perimeter : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (P : J → Bits (Rim n)),
    limited (around P) k → CyclicTest.good (n := 4*n+3) P b

def Spokes : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, ∀ {J : Type} [Fintype J] {n : ℕ} (M : J → Bits (Fin (n+1))),
    limited (wheel M) k → editRows M Set.univ b

end GroupOptimization.GeneralDeltaIP.SquareTest
