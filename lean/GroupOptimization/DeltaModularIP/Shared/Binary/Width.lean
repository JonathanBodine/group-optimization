import GroupOptimization.DeltaModularIP.Shared.Minimum.Shore

/-!
# The component test

A connected summand is a connected component on its own labels. We
quantify over disjoint sums up to relabelling to avoid choosing any
ordering of the components. A component of one label costs zero.
-/


/-! # Branch-width and uniformly controlled witnesses

Root a subcubic leaf tree at a subdivided edge. Each subtree gives the
set of its labels, and every cut is measured in the original space.
The width convention here uses the cut order itself.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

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

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Existence and duality of bounded-width layouts -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module

variable {K ι : Type} [Field K] {U : Submodule K (ι → K)} {S : Set ι} {w v : ℕ}

theorem Layout.cut_le (h : Layout U w S) : cutOrder U S ≤ w := by
  cases h with
  | leaf _ hc | fork _ _ _ hc => exact hc

theorem Layout.mono (h : Layout U w S) (hw : w ≤ v) : Layout U v S := by
  induction h with
  | leaf hs hc => exact .leaf hs (hc.trans hw)
  | fork hd _ _ hc ih it => exact .fork hd ih it (hc.trans hw)

theorem branchWidth_le_of_layout (h : BranchAtMost U w) : branchWidth U ≤ w :=
  Nat.sInf_le (s := {w : ℕ | BranchAtMost U w}) h

variable [Fintype ι]

theorem Layout.dual (h : Layout U w S) : Layout (Binary.dual U) w S := by
  induction h with
  | leaf hs hc => exact .leaf hs (by rwa [cutOrder_dual])
  | fork hd _ _ hc ih it => exact .fork hd ih it (by rwa [cutOrder_dual])

variable (U)

/-- Peel off one singleton at a time. Every cut is bounded by the rank. -/
theorem layout_rank (S : Set ι) : Layout U (finrank K U) S := by
  classical
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact .leaf (by simp) (cutOrder_le_finrank _ _)
  | @insert a S ha _ ih =>
    rw [← Set.singleton_union]
    exact .fork (Set.disjoint_singleton_left.mpr ha)
      (.leaf (by simp) (cutOrder_le_finrank _ _)) ih (cutOrder_le_finrank _ _)

theorem branchWidth_le_rank : branchWidth U ≤ finrank K U :=
  branchWidth_le_of_layout (layout_rank U Set.univ)

theorem branchWidth_le_card : branchWidth U ≤ Nat.card ι := by
  apply (branchWidth_le_rank U).trans
  rw [Nat.card_eq_fintype_card, ← finrank_pi (R := K)]
  exact U.finrank_le

theorem branchAtMost_width : BranchAtMost U (branchWidth U) := by
  have h : {w : ℕ | BranchAtMost U w}.Nonempty := ⟨_, layout_rank U Set.univ⟩
  exact Nat.sInf_mem h

theorem branchWidth_le_iff (w : ℕ) : branchWidth U ≤ w ↔ BranchAtMost U w :=
  ⟨fun h ↦ Layout.mono (branchAtMost_width U) h, branchWidth_le_of_layout⟩

@[simp] theorem branchWidth_dual : branchWidth (dual U) = branchWidth U := by
  apply le_antisymm
  · exact branchWidth_le_of_layout (Layout.dual (branchAtMost_width U))
  · have h := Layout.dual (branchAtMost_width (dual U))
    rw [dual_dual] at h
    exact branchWidth_le_of_layout h

end GroupOptimization.DeltaModularIP.Shared.Binary
