import GroupOptimization.DeltaModularIP.ApproximationThroughSignedGraphs.SplittingDefect

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical
open Approx
open Shared.Binary in
private theorem approximationSplitCost_aux_order {E : Type} [Fintype E]
    (L : RationalSpace E) (V : BinarySpace E) (X : Set E) :
    cutOrder L X ≤ cutOrder V X + defect L V := by
  have gap {F : Type} [Fintype F] (U : RationalSpace F) (W : BinarySpace F) :
      finrank ℚ U ≤ finrank (ZMod 2) W + defect U W ∧
      finrank (ZMod 2) W ≤ finrank ℚ U + defect U W := by
    have a := finrank_le_finrank_add_distance (bin U) W
    have b := finrank_le_finrank_add_distance W (bin U)
    rw [distance_comm] at b
    have c : finrank (ZMod 2) (bin U) = finrank ℚ U :=
      Shared.Saturation.finrank_modTwo U
    have d := distance_le_codimSum (bin U) W
    rw [defect, dsym_eq]
    omega
  have bound (S : Set E) [Fintype S] :
      cutOrder L S ≤ cutOrder V S + defect (proj L S) (proj V S) +
        defect (sect L S) (sect V S) := by
    have a := (gap (proj L S) (proj V S)).1
    have b := (gap (sect L S) (sect V S)).2
    rw [← conn_eq, ← conn_eq, conn, conn]
    omega
  have a := bound X
  have b := bound Xᶜ
  rw [cutOrder_compl, cutOrder_compl] at b
  have c := splittingDefect L V X
  have d := splittingDefect L V Xᶜ
  have swap (Y Z : Set E) (u : Fintype Y) (v : Fintype Z) (e : Y = Z) :
      @defect _ u (sect L Y) (sect V Y) = @defect _ v (sect L Z) (sect V Z) := by
    subst Z
    congr 1
    exact Subsingleton.elim _ _
  have d' : defect (proj L Xᶜ) (proj V Xᶜ) + defect (sect L X) (sect V X) ≤ defect L V := by
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) d
    · congr 1
      exact Subsingleton.elim _ _
    · exact @swap _ _ _ _ (compl_compl X).symm
  omega

open Shared.Binary in
private theorem approximationSplitCost_aux_product {E : Type} [Fintype E]
    (L : RationalSpace E) (X : Set E) (i j : Bool) :
    distance L (cutSum X (optionAt L X i) (optionAt L Xᶜ j)) ≤ cutOrder L X := by
  rw [cutSum_eq]
  let A := sectionSpace L X
  let B := sectionSpace L Xᶜ
  let S := Shared.Binary.cutSum X A B
  have low (Y : Set E) (t : Bool) : sectionSpace L Y ≤ optionAt L Y t := by
    cases t
    · exact sectionSpace_le_project L Y
    · exact le_rfl
  have hs : S ≤ L := cutSum_sectionSpace_le L X
  have hp : S ≤ Shared.Binary.cutSum X (optionAt L X i) (optionAt L Xᶜ j) := by
    intro x hx
    obtain ⟨a, b⟩ := mem_cutSum.mp hx
    exact mem_cutSum.mpr ⟨low X i a, low Xᶜ j b⟩
  have hm := Submodule.finrank_mono (le_inf hs hp)
  have h₁ : finrank ℚ L - finrank ℚ S = cutOrder L X := by
    rw [← codimSum_of_le hs, codimSum_comm]
    exact codimSum_cutSum_section L X
  have h₂ := cutOrder_add_finrank_sectionSpace L X
  have h₃ := cutOrder_add_finrank_sectionSpace L Xᶜ
  rw [cutOrder_compl] at h₃
  have pin (Y : Set E) : optionAt L Y true = sectionSpace L Y := rfl
  have drop (Y : Set E) : optionAt L Y false = project L Y := rfl
  cases i <;> cases j
  · exact (distance_le_codimSum _ _).trans (codimSum_cutSum_project L X).le
  all_goals
    rw [distance_le_iff]
    first
    | rw [pin X, drop Xᶜ] at hm ⊢
    | rw [drop X, pin Xᶜ] at hm ⊢
    | rw [pin X, pin Xᶜ] at hm ⊢
    unfold S A B at hm h₁
    rw [finrank_cutSum] at hm h₁ ⊢
    constructor <;> omega

/-- Equation (10.2) (Cost of splitting). In the splitting case of Theorem B
the inexact nonzero input has a regular comparison, the tree cut has order
at most two, both sides are bad and the two options are chosen as specified.
The recursive outputs R' and R'' enter only through their distances. -/
theorem approximationSplitCost {E : Type} [Fintype E] (L : RationalSpace E)
    (V : BinarySpace E) (hV : Regular V) (hL : L ≠ ⊥) (h : ¬ Exact L V)
    (X : Set E) (order : conn V X ≤ 2) (i j : Bool) (choice : SplitChoice L V X i j)
    (R' : RationalSpace X) (R'' : RationalSpace ↥(Xᶜ)) :
    dist L (cutSum X R' R'') ≤ 2 + defect L V +
      dist (optionAt L X i) R' + dist (optionAt L Xᶜ j) R'' := by
  let A := optionAt L X i
  let B := optionAt L Xᶜ j
  have h₁ : dist L (cutSum X A B) ≤ 2 + defect L V :=
    (approximationSplitCost_aux_product L X i j).trans
      ((approximationSplitCost_aux_order L V X).trans
        (Nat.add_le_add_right (by rwa [← conn_eq]) _))
  have h₂ : dist (cutSum X A B) (cutSum X R' R'') ≤ dist A R' + dist B R'' := by
    have he : cutSum X A B ⊓ cutSum X R' R'' = cutSum X (A ⊓ R') (B ⊓ R'') := by
      ext x
      simp only [cutSum_eq, Submodule.mem_inf, Shared.Binary.mem_cutSum]
      tauto
    unfold dist
    rw [he, cutSum_eq, cutSum_eq, cutSum_eq, Shared.Binary.finrank_cutSum,
      Shared.Binary.finrank_cutSum, Shared.Binary.finrank_cutSum]
    omega
  rw [add_assoc]
  exact (Shared.Binary.distance_triangle L (cutSum X A B) _).trans
    (Nat.add_le_add h₁ h₂)

end GroupOptimization.DeltaModularIP
end
