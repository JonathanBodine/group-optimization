import GeneralDeltaChallenges.AstraDiskPolygon
import GeneralDeltaIP.AstraDisk.Drawing

/-! # Simple traces and truncating a polygonal chain -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical

variable {x y z w : Plane} {A B C D : Set Plane} {S : Set (Plane × Plane)} {O : Set Sphere}

lemma PlaneArc.iff : PlaneArc x y A ↔ Schoenflies.IsArcBetween A x y := by
  unfold PlaneArc Schoenflies.IsArcBetween
  exact exists_congr fun _ ↦ by tauto

namespace Chain

variable {s : Bool}

lemma endpoints (h : Chain s x y A B) : x ∈ A ∧ y ∈ A ∧ x ∈ B ∧ y ∈ B ∧ B ⊆ A := by
  induction h with
  | start => exact ⟨rfl,rfl,rfl,rfl,Subset.rfl⟩
  | @step y z A B _ _ ih =>
    obtain ⟨hx,_,hx',_,sub⟩ := ih
    refine ⟨Or.inl hx,Or.inr (right_mem_segment ..),Or.inr (Or.inl hx'),Or.inl rfl,?_⟩
    rintro _ (rfl|h|h)
    · exact Or.inr (right_mem_segment ..)
    · exact Or.inl (sub h)
    exact Or.inl h.1

lemma polygonal (h : Chain s x y A B) : Schoenflies.IsPolygonal A := by
  induction h with
  | start => exact ⟨[x],rfl⟩
  | @step y z A B h _ ih =>
    exact ih.union (Schoenflies.isPolygonal_segment y z)
      ⟨y,h.endpoints.2.1,left_mem_segment ..⟩

lemma simple (h : Chain true x y A B) : x = y ∧ A = {x} ∨ Schoenflies.IsArcBetween A x y := by
  induction h with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | @step y z A B _ clean ih =>
    obtain ⟨ne,meet⟩ := clean rfl
    right
    rcases ih with ⟨rfl,rfl⟩|arc
    · rw [union_eq_self_of_subset_left (singleton_subset_iff.mpr (left_mem_segment ℝ x z))]
      exact Schoenflies.isArcBetween_segment ne
    exact arc.concatenate (Schoenflies.isArcBetween_segment ne) fun u hu hs ↦
      show u ∈ ({y} : Set Plane) from meet ▸ ⟨hu,hs⟩

lemma truncate (h : Chain true x y A B) (hw : w ∈ A) :
    ∃ C ⊆ A, ∃ D ⊆ insert w B, Chain true x w C D := by
  induction h with
  | start =>
    rw [show w = x from hw]
    exact ⟨_,Subset.rfl,_,subset_insert _ _,.start⟩
  | @step y z A B h clean ih =>
    by_cases inside : w ∈ A
    · obtain ⟨C,hc,D,hd,p⟩ := ih inside
      exact ⟨C,hc.trans subset_union_left,D,hd.trans (insert_subset_insert
        (subset_union_left.trans (subset_insert _ _))),p⟩
    have hs := hw.resolve_left inside
    have ne : y ≠ w := fun eq ↦ inside (eq ▸ h.endpoints.2.1)
    have sub : seg y w ⊆ seg y z := (convex_segment y z).segment_subset (left_mem_segment ..) hs
    have eq : A ∩ seg y w = {y} :=
      Subset.antisymm ((inter_subset_inter (Subset.rfl : A ⊆ A) sub).trans (clean rfl).2.subset)
        (singleton_subset_iff.mpr ⟨h.endpoints.2.1,left_mem_segment ..⟩)
    refine ⟨_,union_subset_union_right _ sub,_,?_,h.step (fun _ ↦ ⟨ne,eq⟩)⟩
    exact insert_subset_insert ((union_subset_union_right _ (inter_subset_inter (Subset.rfl : A ⊆ A) sub)).trans
      (subset_insert _ _))

end Chain

end GroupOptimization.GeneralDeltaIP.Astra.Disk
