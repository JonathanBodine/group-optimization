import GeneralDeltaChallenges.BlockWidth
import GeneralDeltaChallenges.Width

/-! # D.17. Leaf trees on singleton and triangle classes -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations
open scoped Classical

variable {M C : Type} {U : Space M} {s : M → C} {A B : Set M} {X Y : Set C} {k : ℕ}


/-- Root at a subdivided edge. All leaves are single classes and every
fork has two nonempty children. Suppressing the root gives the unrooted
tree whose inner vertices all have degree three. -/
inductive ClassTree (U : Space M) (s : M → C) (k : ℕ) : Set C → Prop where
  | leaf (i : C) (h : cutOrder U (s ⁻¹' {i}) ≤ k) : ClassTree U s k {i}
  | fork {X Y : Set C} (d : Disjoint X Y) (l : ClassTree U s k X) (r : ClassTree U s k Y)
      (h : cutOrder U (s ⁻¹' (X ∪ Y)) ≤ k) : ClassTree U s k (X ∪ Y)

def TriangleTrees : Prop :=
  ∀ {M C : Type} [Fintype M] [Fintype C] (U : Space M) (s : M → C) (k : ℕ),
    Function.Surjective s → 2 ≤ Fintype.card C → (∀ i, Device.Shape U (s ⁻¹' {i})) →
    branchWidth U ≤ k → ClassTree U s (3*k) Set.univ

end GroupOptimization.GeneralDeltaIP.Astra.Disk
