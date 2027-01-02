import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.Binary.WidthBalanced
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared
open Binary in
private theorem boundedBranchWidth_aux_split (V : BinarySpace E) (S : Set E) :
    Binary.regularDistance V ≤ Binary.cutOrder V S + Binary.regularDistance (project V S) +
      Binary.regularDistance (sectionSpace V Sᶜ) := by
  let W := Binary.cutSum S (project V S) (sectionSpace V Sᶜ)
  have le : Binary.cutSum S (sectionSpace V S) (sectionSpace V Sᶜ) ≤ V ⊓ W :=
    le_inf (cutSum_sectionSpace_le V S) fun _ hx ↦
      mem_cutSum.mpr ⟨sectionSpace_le_project _ _ (mem_cutSum.mp hx).1, (mem_cutSum.mp hx).2⟩
  have dim := Submodule.finrank_mono le
  rw [finrank_cutSum] at dim
  have h := finrank_sectionSpace_add_finrank_project V Sᶜ
  rw [compl_compl] at h
  have gap : distance V W ≤ cutOrder V S := by
    have := cutOrder_add_finrank_sectionSpace V S
    have hw : finrank (ZMod 2) W = finrank (ZMod 2) V := by
      unfold W
      rw [finrank_cutSum, add_comm, h]
    rw [distance, hw, max_self]
    omega
  rw [add_assoc]
  exact (regularDistance_triangle V W).trans
    (Nat.add_le_add gap (regularDistance_cutSum_le S _ _))

open Binary in
private theorem boundedBranchWidth_aux_node (V : BinarySpace E) {S : Set E} {w : ℕ}
    (tree : Binary.Layout V w S) (bad : ¬ Binary.Regular (project V S)) :
    ∃ A, cutOrder V A ≤ w ∧ ¬ Binary.Regular (project V A) ∧
      regularDistance (project V A) ≤ w := by
  induction tree with
  | @leaf S small _ =>
    exfalso
    apply bad
    apply regularDistance_eq_zero_iff.mp
    rw [Nat.card_eq_fintype_card] at small
    have := regularDistance_le_corank (project V S)
    have := regularDistance_le_finrank (project V S)
    omega
  | @fork X Y dis left right order ih₁ ih₂ =>
    by_cases h₁ : Binary.Regular (project V X)
    · by_cases h₂ : Binary.Regular (project V Y)
      · refine ⟨X ∪ Y, order, bad, ?_⟩
        let A : Set ↥(X ∪ Y) := Subtype.val ⁻¹' X
        have nested (P : Set ↥(X ∪ Y)) (Z : Set E)
            (inside : ∀ i : P, i.val.val ∈ Z) (reg : Binary.Regular (project V Z)) :
            Binary.Regular (project (project V (X ∪ Y)) P) := by
          let p : P → Z := fun i ↦ ⟨i.val.val, inside i⟩
          have eq : project (project V (X ∪ Y)) P = Replication.copies (project V Z) p := by
            rw [project, project, Replication.copies, project, ← Submodule.map_comp,
              ← Submodule.map_comp]
            rfl
          rw [eq]
          exact Replication.regular p reg
        have reg₁ := nested A X (fun i ↦ i.property) h₁
        have reg₂ := nested Aᶜ Y (fun i ↦ i.val.property.resolve_left i.property) h₂
        have step := (Flag.split (project V (X ∪ Y)) A).1
        rw [reg₁.zero, reg₂.zero, zero_add, zero_add] at step
        exact step.trans ((cutOrder_project_le V (X ∪ Y) X).trans left.cut_le)
      · exact ih₂ h₂
    · exact ih₁ h₁

open Binary in
private theorem boundedBranchWidth_aux_induction (k w : ℕ) (V : BinarySpace E)
    (count : Flag.nonregularity V ≤ k) (width : Binary.branchWidth V ≤ w) :
    regularDistance V ≤ 2 * k * w := by
  induction k generalizing E with
  | zero =>
    rw [((Flag.vanishing V).mp (Nat.eq_zero_of_le_zero count)).zero]
    exact Nat.zero_le _
  | succ k ih =>
    by_cases reg : Binary.Regular V
    · rw [reg.zero]
      exact Nat.zero_le _
    have bad : ¬ Binary.Regular (project V Set.univ) := by
      intro h
      apply reg
      apply Flag.regular_of_full_grade
      exact Flag.regular_grade_of_regular_project _ (Set.empty_subset _) h
    obtain ⟨A, cut, hn, cost⟩ := boundedBranchWidth_aux_node V
      ((branchWidth_le_iff V w).mp width) bad
    have less : Flag.nonregularity (sectionSpace V Aᶜ) ≤ k := by
      have := (Flag.concat V A).trans count
      have nz := mt (Flag.vanishing _).mp hn
      omega
    have tail := ih _ less ((branchWidth_section_le V Aᶜ).trans width)
    have step := boundedBranchWidth_aux_split V A
    rw [Nat.mul_succ, Nat.add_mul]
    omega

/-- Theorem 6.3 (Bounded branch-width). Twice the product of layer number and
branch-width bounds the distance to regularity. -/
theorem boundedBranchWidth (V : BinarySpace E) :
    dreg V ≤ 2 * layers V * branchWidth V := by
  rw [dreg_eq, layers_eq, branchWidth_eq]
  exact boundedBranchWidth_aux_induction _ _ V le_rfl le_rfl

end GroupOptimization.DeltaModularIP
end
