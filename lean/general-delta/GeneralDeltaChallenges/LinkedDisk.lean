import GeneralDeltaChallenges.LinkedRead

/-! # The ordered boundary of the test grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest Exterior SquareTest Readout Interpolation

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

def start (a : Fin 4) (t : Fin (n+1)) : Grid.Vertex (n+1) :=
  ![(t.castSucc,0),(Fin.last _,t.castSucc),(t.rev.succ,Fin.last _),(0,t.rev.succ)] a

def boundary (i : Rim n) := uncurry start (finProdFinEquiv.symm i)

def edges (x : Bits (Grid.Vertex (n+1))) := x ∘ boundary

def Trace : Prop :=
  ∀ {n : ℕ} (x : Bits (Grid.Vertex (n+1))),
    cyclic (4*n+3) (edges x) = Grid.difference (n+1) x ∘ rimEdge

def BoundaryInj : Prop :=
  ∀ {n : ℕ}, Injective (boundary (n := n))

def EdgeTest : Prop :=
  ∀ {J : Type} {n : ℕ} (f : J → Bits (Rim n)),
    test (derivative (4*n+3) ∘ f) edges (Grid.difference (n+1)) = around f

def square [Fintype E] (T : Relations.Rel E (Fin (n+1))) (m k : ℕ) :=
  ∀ u : Rim m ↪o Fin (n+1), ∃ p, groups u p ∧
    limit (restrictTo p T) edges (Grid.difference (m+1)) k

def TestSamples : Prop :=
  ∀ {E : Type} [Fintype E] {n m k : ℕ} (T : Relations.Rel E (Fin (n+1))),
    square T m k → ∀ (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits (Fin (n+1)))
      (D : Set E) (v : E → Bits E),
    Coordinates T W H (cyclic n) (derivative n) → IdentityRows W D v →
    ∀ u : Rim m ↪o Fin (n+1), limited (around (select (fun i : D ↦ H (v i.val)) u)) k

def DiskTables : Prop :=
  ∀ k : ℕ, ∃ b m : ℕ, 2 ≤ m ∧
    ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
    4*m+3 ≤ n → translation T → freeInput T → square T m k → cyclicTest T b

def Short : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
    repair (dual T) (Fintype.card M)

def DiskRepair : Prop :=
  ∀ k : ℕ, ∃ e m : ℕ, 2 ≤ m ∧
    ∀ {E : Type} [Fintype E] {n : ℕ} (T : Relations.Rel E (Fin (n+1))),
    translation T → freeInput T → square T m k → within T e

end GroupOptimization.GeneralDeltaIP.LinkedTest
