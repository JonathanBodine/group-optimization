import GeneralDeltaChallenges.SquareTest

/-! # Face potentials with boundary attachments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Replication Readout PairRepair CyclicTest
open GroupOptimization.GeneralDeltaIP.Flag

variable {X Y Z I J K E F M N R C S T V W : Type}
    {d h k m n p r s t l b : ℕ}

def transpose [Fintype J] (P : J → Bits I) (a : Bits J) : Bits I :=
  fun i ↦ ∑ j, a j * P j i

def spread [Fintype I] (l : I → E) (b : Bits I) : Bits E :=
  fun e ↦ ∑ i, if l i = e then b i else 0

def liftRows [Fintype I] (l : I → E) (P : J → Bits I) (x : Bits E) : Bits (J ⊕ E) :=
  Sum.elim (fun j ↦ P j ⬝ᵥ (x ∘ l)) x

def liftDual [Fintype I] [Fintype J] (l : I → E) (P : J → Bits I)
    (a : Bits J) (y : Bits E) : Bits (J ⊕ E) :=
  Sum.elim a (y + spread l (transpose P a))

def Duality : Prop :=
  ∀ {E I J X Y : Type} [Fintype E] [Fintype I] [Fintype J] (l : I → E)
    (P : J → Bits I) (f : X → Bits E) (g : Y → Bits E) (U : Space E),
    presents U f → presents (dual U) g → ∀ k, limited (liftRows l P ∘ f) k →
    limited (fun z : Bits J × Y ↦ liftDual l P z.1 (g z.2)) k

def RimLabels : Prop :=
  ∀ {n : ℕ}, Injective (rimEdge (n := n)) ∧
    ∀ (a : Fin 4) (t : Fin (n+1)),
    rimEdge (slot a t) = edge a t ∧ rimCell (slot a t) = cell a t ∧
    (slot a t).val = a.val*(n+1)+t.val

abbrev DualLabels (n : ℕ) (J : Type) := J ⊕ Grid.Edge n ⊕ Rim n

def attached [Fintype J] (P : J → Bits (Rim n)) (w : Bits J × Bits (Grid.Vertex n)) :
    Bits (DualLabels n J) :=
  Sum.elim w.1 (Sum.elim (Grid.difference n w.2)
    (fun i ↦ w.2 (rimCell i) + transpose P w.1 i))

def Faces : Prop :=
  ∀ {J : Type} [Fintype J] {n k : ℕ} (P : J → Bits (Rim n)),
    limited (around P) k → limited (attached P) k

end GroupOptimization.GeneralDeltaIP.SquareTest
