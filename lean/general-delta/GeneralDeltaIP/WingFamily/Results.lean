import GeneralDeltaChallenges.WingGroups
import GeneralDeltaIP.TangleClosure.Results

/-! # The tangle and the cut function on the block labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} (p : ι → C)

theorem region_empty : region p ∅ = ∅ := by ext; simp [region]

theorem region_single (c : C) : region p {c} = fiber p c := by
  ext; simp [region,fiber]

theorem region_union (S T : Finset C) :
    region p (S ∪ T) = region p S ∪ region p T := by ext; simp [region]

theorem region_inter (S T : Finset C) :
    region p (S ∩ T) = region p S ∩ region p T := by ext; simp [region]

theorem region_diff (S T : Finset C) :
    region p (S \ T) = region p S \ region p T := by ext; simp [region]

theorem region_compl [Fintype C] (S : Finset C) : region p Sᶜ = (region p S)ᶜ := by
  ext; simp [region]

theorem region_mono {S T : Finset C} (h : S ⊆ T) : region p S ⊆ region p T :=
  fun _ hi ↦ h hi

theorem region_whole (S : Finset C) : Whole p (region p S) := by
  intro i j he
  change p i ∈ S → p j ∈ S
  rw [he]
  exact id

theorem familyOfBlocks : FamilyOfBlocks := by
  intro ι C _ _ B P p L t part
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [order,region_empty]
  · intro S
    rw [order,region_compl,cutOrder_compl]
    rfl
  · intro S T
    simp only [order,region_union,region_inter]
    exact cutOrder_submodular _ _ _
  · intro S hs
    rw [region_compl]
    exact t.orient _ hs
  · rw [region_empty]
    exact t.empty
  · intro c
    rw [order,region_single]
    exact part c
  · intro S T hs hp h ht
    exact t.subset hs hp (region_mono p h) ht
  intro S T hs hp ht hq hu
  rw [order,region_union] at hu
  rw [region_union]
  exact t.union hs ht hp hq hu

end GroupOptimization.GeneralDeltaIP.Wing
