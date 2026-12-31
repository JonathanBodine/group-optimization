import GeneralDeltaChallenges.WingPartition
import GeneralDeltaIP.BlockChoose.Results

/-! # Writing a binary reading in private coordinates

Choose coordinate slots for the entire projected space and lift the
unit vectors on these slots back to the original space. A linear form
determined by the projection is the sum of those slots whose unit lift
is read as one.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Block Binary Module Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    {D : Set ι} {g : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2}

theorem Reads.sparse (h : Reads U D g) :
    ∃ S : Finset D, S.card ≤ finrank (ZMod 2) (project U D) ∧
      ∀ x ∈ U, g x = ∑ i ∈ S, x i := by
  obtain ⟨J,_,hp⟩ := choose_eq (project U D) Set.univ
  have size : J.toFinset.card ≤ finrank (ZMod 2) (project U D) := by
    have eq := hp.card
    rw [Set.univ_inter,Nat.card_eq_fintype_card,← Set.toFinset_card] at eq
    exact eq.trans_le ((Submodule.finrank_mono (sectionSpace_le_project _ _)).trans
      (finrank_project_le _ _))
  have units (i : D) : ∃ x ∈ U, ∀ j ∈ J, x j = if j = i then 1 else 0 := by
    obtain ⟨v,⟨x,hx,rfl⟩,_,eq⟩ := (hp (fun j ↦ if j = i then 1 else 0)).exists
    exact ⟨x,hx,fun j hj ↦ eq j ⟨Set.mem_univ _,hj⟩⟩
  choose f hf unit using units
  refine ⟨J.toFinset.filter (fun i ↦ g (f i) ≠ 0),(card_filter_le ..).trans size,?_⟩
  intro x hx
  let y := ∑ i ∈ J.toFinset, x i • f i
  have hy : y ∈ U := U.sum_mem fun i _ ↦ U.smul_mem _ (hf i)
  have agree (j : D) (hj : j ∈ J) : y j = x j := by
    simp only [y,Finset.sum_apply,Pi.smul_apply,unit _ j hj,smul_eq_mul]
    simp [hj]
  have eq : restrictCoords (ZMod 2) D y = restrictCoords (ZMod 2) D x :=
    (hp (restrictCoords (ZMod 2) D x)).unique
      ⟨mem_project.mpr ⟨y,hy,rfl⟩,Set.subset_univ _,fun j hj ↦ agree j hj.2⟩
      ⟨mem_project.mpr ⟨x,hx,rfl⟩,Set.subset_univ _,fun _ _ ↦ rfl⟩
  have same := h (x - y) (U.sub_mem hx hy)
    (fun i hi ↦ sub_eq_zero.mpr (congrFun eq ⟨i,hi⟩).symm)
  rw [map_sub,sub_eq_zero] at same
  rw [same,show g y = ∑ i ∈ J.toFinset, x i * g (f i) by simp [y],sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases zero : g (f i) = 0
  · simp [zero]
  have one : g (f i) = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ zero
  simp [one]

end GroupOptimization.GeneralDeltaIP.Wing
