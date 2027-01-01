import GeneralDeltaChallenges.Paper3Boundary
import GeneralDeltaChallenges.Paper3Repair
import GeneralDeltaChallenges.RepairTable
import GeneralDeltaChallenges.RepairFinish
import GeneralDeltaChallenges.SquareTestFaces

/-! # 9.4–9.7 and D.43–44. Uniform estimates on charts and grids -/

noncomputable section
set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Paper.S3 PairRepair SquareTest

def AllBases : Prop :=
  Interpolation.SmallChange ∧ Interpolation.FindMinimal ∧ Interpolation.BetweenTables ∧
  Interpolation.Uniform ∧ Boundary.BasisInterpolation

def WholeChart : Prop := CyclicTest.SampleSparse ∧ CyclicTest.SampleBoth

def BoundaryTests : Prop :=
  TableBound ∧ MatrixTables ∧ FourTimes ∧ EvenRepair ∧ SimultaneousRepair ∧ Boundary.GridBound

def Thinning : Prop :=
  ∀ a b m n : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ m → a*(b+1)^(b*m) ≤ n →
    ∀ (term : Fin n → Fin a) (pair : Fin n → Fin n → Fin b),
    ∃ (e : Fin m ↪o Fin n) (x : Fin a) (y : Fin b),
      (∀ i, term (e i) = x) ∧ ∀ i j, i < j → pair (e i) (e j) = y

def ThreeCopies : Prop :=
  ∀ {I J : Type} (f : J → Bits I), Laminar.forbidden f 3 → ¬ Interpolation.laminar f Set.univ

def crossing {n : ℕ} : Grid.Edge n → Grid.Edge (n+1)
  | .inl (i,j) => .inr (i.castSucc.succ,j)
  | .inr (i,j) => .inl (i,j.castSucc.succ)

def label {n : ℕ} {J : Type} : DualLabels n J → J ⊕ Grid.Edge (n+1) :=
  Sum.elim Sum.inl (Sum.elim (Sum.inr ∘ crossing) (Sum.inr ∘ rimEdge))

/-- With n+2 vertices on a side, the physical labels are in the order
additional elements, internal edges, and perimeter edges. -/
def DualGrid : Prop :=
  ∀ {J : Type} [Fintype J] {n : ℕ} (P : J → Bits (Rim n))
    (V : Space (J ⊕ Grid.Edge (n+1))), Readout.presents V (around P) →
    Function.Bijective (label (n := n) (J := J)) ∧
    ∀ z, z ∈ dual V ↔ ∃ w, attached P w = z ∘ label

end GroupOptimization.GeneralDeltaIP.Astra.Disk
