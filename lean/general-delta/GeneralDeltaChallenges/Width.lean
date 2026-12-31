import GeneralDeltaChallenges.Shore
import GeneralDeltaChallenges.Minors

/-! # Branch-width and uniformly controlled witnesses

Root a subcubic leaf tree at a subdivided edge. Each subtree gives the
set of its labels, and every cut is measured in the original space.
The width convention here uses the cut order itself.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Cap Replication Saturation Triangular

variable {K ι : Type} [Field K]

/-- A binary tree on a subset of the labels. Empty leaves let us restrict
a layout to any minor without contracting edges in the tree. -/
inductive Layout (U : Submodule K (ι → K)) (w : ℕ) : Set ι → Prop where
  | leaf {S : Set ι} (h : Nat.card S ≤ 1) (hc : cutOrder U S ≤ w) : Layout U w S
  | fork {S T : Set ι} (hd : Disjoint S T) (hs : Layout U w S) (ht : Layout U w T)
      (hc : cutOrder U (S ∪ T) ≤ w) : Layout U w (S ∪ T)

def BranchAtMost (U : Submodule K (ι → K)) (w : ℕ) : Prop := Layout U w Set.univ

noncomputable def branchWidth (U : Submodule K (ι → K)) : ℕ :=
  sInf {w : ℕ | BranchAtMost U w}

/-- Width is attained, invariant under relabelling and duality, and
monotone under minors. For at least two labels there is a balanced cut. -/
def BranchProperties : Prop :=
  (∀ {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K)),
    BranchAtMost U (branchWidth U) ∧ branchWidth U ≤ Nat.card ι ∧
    (∀ w, branchWidth U ≤ w ↔ BranchAtMost U w) ∧
    branchWidth (dual U) = branchWidth U ∧
    (∀ {κ : Type} [Fintype κ] (e : κ ≃ ι), branchWidth (copies U e) = branchWidth U) ∧
    (∀ {κ : Type} (V : Submodule K (κ → K)), Minor U V → branchWidth V ≤ branchWidth U) ∧
    (2 ≤ Nat.card ι → ∃ S : Set ι, cutOrder U S ≤ branchWidth U ∧
      Nat.card ι ≤ 3 * min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι)))) ∧
  (∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (g : ℕ → ℕ),
    Monotone g → (∀ w, 0 < g w) → Minimum.Controlled U g → Nat.card ι ≤ 3 * g (branchWidth U))

/-- If distance is unbounded, a single cap and a single shore bound
admit arbitrarily large distance and branch-width in both polarities. -/
def BranchFamily : Prop :=
  ¬ BoundedDistance →
    ∃ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D ∧ Monotone g ∧ (∀ t, 0 < g t) ∧
    ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
      rho L ≤ D ∧
      ∀ U ∈ ({modTwo L, dual (modTwo L)} : Set (Submodule (ZMod 2) (ι → ZMod 2))),
        k ≤ regularDistance U ∧ tau U ≤ Nat.log 2 D ∧ Minimum.Controlled U g ∧ k ≤ branchWidth U

end GroupOptimization.GeneralDeltaIP.Binary
