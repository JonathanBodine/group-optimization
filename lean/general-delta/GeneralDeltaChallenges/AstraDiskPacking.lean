import GeneralDeltaChallenges.Paper3WallPacking

/-! # Packing with even offsets, including zero parameters -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

namespace Packing

open Set WallGraph Paper.S3

/-- A restored wall edge cannot enlarge the compass. Record the closure
condition on all edges of the restored graph explicitly. -/
def Restored {E V : Type} {a b : E → V} {r h : ℕ} (W : Drawing a b univ r)
    (R : Drawing a b univ h) (D : Set V) :=
  ∀ e, (a e ∉ D ∧ b e ∉ D) ∨ e ∈ range W.steps →
    hit a b (yard R D \ outline R) e → a e ∈ yard R D ∧ b e ∈ yard R D

def Outcome {E V : Type} {a b : E → V} {r : ℕ} (p t h : ℕ) (W : Drawing a b univ r) :=
  CliqueModel a b p ∨
    ∃ (D : Set V) (R : Fin t → Drawing a b univ (h+1)), D.ncard < p.choose 2 ∧
      Pairwise (fun i j ↦ Disjoint (range (R i).nodes) (range (R j).nodes)) ∧
      ∀ i, (∃ x y, Even x ∧ Even y ∧ Aligned W (R i) x y) ∧
        Good W (R i) D ∧ Restored W (R i) D

end Packing

def FlatSubwalls : Prop :=
  ∀ p t h : ℕ, 2 ≤ h → Even h → ∃ r : ℕ, Even r ∧ p^2+2 ≤ r ∧ h ≤ r ∧
    ∀ {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
      (W : WallGraph.Drawing a b Set.univ (r+1)), Packing.Outcome p t h W

end GroupOptimization.GeneralDeltaIP.Astra.Disk
