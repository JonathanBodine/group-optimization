import GeneralDeltaChallenges.LaminarConverse

/-! # Reading a smaller cyclic list -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.CyclicTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Interpolation

variable {I J L K : Type} {A B C D X Y Z : Set I} {P Q : Set (Set I)}
    {R S T : Set J} {f g h : J → Bits I} {i j l : J} {x y z : I} {m n k r t : ℕ}

def readCols (p : L → I) : Bits I →ₗ[ZMod 2] Bits L := LinearMap.pi (fun l ↦ LinearMap.proj (p l))

def select (f : J → Bits I) (p : L → I) := readCols p ∘ f

def derivative (n : ℕ) := (LinearMap.toMatrix' (cyclic n)).vecMulLinear

def changesAt (f : J → Bits (Fin (n+1))) (k : ℕ) :=
  editRows (derivative n ∘ f) Set.univ k

def good (f : J → Bits (Fin (n+1))) (k : ℕ) :=
  changesAt f k ∨ laminarCost f Set.univ k

def CyclicReading : Prop :=
  ∀ n, Bijective (after n) ∧ transposes (cyclic n) (derivative n) ∧
    ∀ x i, derivative n x (after n i) = x (after n i) + x i

def KeepAdjacent : Prop :=
  ∀ {m n : ℕ} (p : Fin (m+1) ↪o Fin (n+1)) (i j : Fin (m+1)),
    after n (p i) = p j → after m i = j

def Pad : Prop :=
  ∀ {m n : ℕ} (C : Set (Fin (n+1))), C.ncard ≤ m+1 → m ≤ n →
    ∃ p : Fin (m+1) ↪o Fin (n+1), C ⊆ Set.range p

def PullCost : Prop :=
  ∀ {I J L : Type} [Fintype I] [Fintype J] [Fintype L] (f : J → Bits I) (D : Set I)
    (g : J → Bits L) (p : L → I) (k : ℕ), Injective p → D ⊆ Set.range p →
    (∀ j i, p i ∈ D → g j i = f j (p i)) →
    editRows g Set.univ k → cost f Set.univ D k

def SparseWitness : Prop :=
  ∀ {J : Type} [Fintype J] {n : ℕ} (f : J → Bits (Fin (n+1))) (k : ℕ),
    ¬changesAt f k → ∃ C : Set (Fin (n+1)), C.ncard ≤ 2 * columnBound (rowBound k) ∧
      ∀ {m : ℕ} (p : Fin (m+1) ↪o Fin (n+1)), C ⊆ Set.range p → ¬changesAt (select f p) k

end GroupOptimization.GeneralDeltaIP.CyclicTest
