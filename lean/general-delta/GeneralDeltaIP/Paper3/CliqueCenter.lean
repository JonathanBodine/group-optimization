import GeneralDeltaChallenges.Paper3Clique
import GeneralDeltaIP.Paper3.FlagWidth
import GeneralDeltaIP.Sum.Regular
import GeneralDeltaIP.CliqueGrade.Results

/-!
# Flag contraction for Lemmas 3.8 and 3.14

Keeping pinned labels as zero columns does not raise the flag number.
A nonregular block of pinned labels therefore spends at least one layer.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


open Replication

variable {E : Type} (U : Space E) (S : Set E)

theorem mem_center_iff {x : Bits E} :
    x ∈ center U S ↔ x ∈ U ∧ ∀ i ∈ S, x i = 0 := by
  exact ⟨fun h ↦ ⟨h.1, fun i hi ↦ congrFun (LinearMap.mem_ker.mp h.2) ⟨i,hi⟩⟩,
    fun h ↦ ⟨h.1, LinearMap.mem_ker.mpr (funext fun i ↦ h.2 _ i.property)⟩⟩

private theorem center_regular_grade (A B : Set E)
    (h : Regular (grade U (S ∪ A) (S ∪ B))) :
    Regular (grade (center U S) A B) := by
  let T : Set ↥(B \ A) := {i | i.val ∉ S}
  let p : T → ↥((S ∪ B) \ (S ∪ A)) := fun i ↦
    ⟨i.val.val,Or.inr i.val.property.1,fun hi ↦ hi.elim i.property i.val.property.2⟩
  have eq : grade (center U S) A B = cutSum T
      (copies (grade U (S ∪ A) (S ∪ B)) p) ⊥ := by
    ext x
    rw [mem_grade,mem_cutSum,mem_copies,Submodule.mem_bot]
    constructor
    · rintro ⟨y,hy,ha,hx⟩
      obtain ⟨hu,hs⟩ := (mem_center_iff U S).mp hy
      refine ⟨⟨_,mem_grade.mpr ⟨y,hu,fun i hi ↦ hi.elim (hs i) (ha i),fun _ ↦ rfl⟩,
        funext fun i ↦ hx i.val⟩,?_⟩
      exact funext fun i ↦ (hx i.val).symm.trans (hs i.val.val (not_not.mp i.property))
    rintro ⟨⟨z,hz,eq⟩,zero⟩
    obtain ⟨y,hu,hh,hz'⟩ := mem_grade.mp hz
    refine ⟨y,(mem_center_iff U S).mpr ⟨hu,fun i hi ↦ hh i (Or.inl hi)⟩,
      fun i hi ↦ hh i (Or.inr hi),?_⟩
    intro i
    by_cases hi : i.val ∈ S
    · exact (hh i.val (Or.inl hi)).trans
        (congrFun zero ⟨i,fun h' ↦ h' hi⟩).symm
    exact (hz' (p ⟨i,hi⟩)).trans (congrFun eq ⟨i,hi⟩)
  rw [eq]
  exact Regular.cutSum (Replication.regular p h) regular_bot

variable [Fintype E]

theorem center_flag_add :
    nonregularity (project U S) + nonregularity (center U S) ≤ nonregularity U := by
  refine le_trans (Nat.add_le_add_left ?_ _) (GroupOptimization.GeneralDeltaIP.Flag.concat U S)
  refine bound_of_chains _ ?_ _ (nonregularity_mem _)
  intro G n hm hb
  apply chain_le _ (fun i ↦ Subtype.val ⁻¹' (S ∪ G i)) n
  · exact fun _ _ h ↦ Set.preimage_mono (Set.union_subset_union Set.Subset.rfl (hm h))
  intro i hi
  apply bad_in_section U Set.subset_union_left
  exact fun h ↦ hb i hi (center_regular_grade U S _ _ h)

theorem center_flag : nonregularity (center U S) ≤ nonregularity U :=
  (Nat.le_add_left _ _).trans (center_flag_add U S)

end GroupOptimization.GeneralDeltaIP.Paper.S3
