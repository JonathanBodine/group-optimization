import GeneralDeltaIP.GridCompress.Pin
import GeneralDeltaIP.GridFree.Results
import GeneralDeltaIP.GridLoop.Results

/-! # Compression to a single marked label

After pinning, free all positions outside the marked restriction.
Such positions belong to no circuit, and the retained ranks determine
both the desired overlaps and the lower bound on nullity.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Mark Relations Block

namespace Compression

variable {E : Type} [Fintype E] {U : Space E} {S T C : Set E}

theorem retained (U : Space E) (sub : S ⊆ T) : rk (free U Tᶜ) S = rk U S := by
  have diff : S \ Tᶜ = S := by ext i; simp; exact fun h ↦ sub h
  have empty : S ∩ Tᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 (sub h.1)
  rw [freeRank,diff,empty,Set.ncard_empty,add_zero]

theorem circuit_sub (h : Circuit (free U Tᶜ) C) : C ⊆ T := by
  by_contra miss
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp miss
  have ss : C \ Tᶜ ⊂ C := ⟨Set.sdiff_subset,fun inc ↦ (inc hi).2 out⟩
  have dep := h.dep
  have ind := h.minimal _ ss
  have := Set.ncard_inter_add_ncard_sdiff_eq_ncard C Tᶜ
  rw [freeRank] at dep
  have keep : C \ Tᶜ ⊆ T := fun _ h ↦ not_not.mp h.2
  rw [retained U keep] at ind
  omega

theorem nullity_univ (U : Space E) (B : Set E) :
    nullity U B ≤ nullity U Set.univ := by
  have rank := Capacity.subadd U B (Set.univ \ B)
  rw [Set.union_sdiff_cancel (Set.subset_univ B)] at rank
  have count := Set.ncard_inter_add_ncard_sdiff_eq_ncard Set.univ B
  rw [Set.univ_inter] at count
  have := Capacity.card U (Set.univ \ B)
  unfold nullity
  omega

end Compression

open Compression

theorem compressMark : CompressMark := by
  intro E _ n U A B omitBoth ne _ small
  obtain ⟨I,sub,f,hf,ind,span⟩ := choose_mark ne small
  let V := free (center U I) (insert f B)ᶜ
  have keep (X : Set E) (sx : X ⊆ B) : rk V X = rk U X :=
    (retained _ (sx.trans (Set.subset_insert f B))).trans (pin_keep ind sx)
  have read (Y : Set E) (sy : Y ⊆ B) :
      rk V (insert f Y) + rk U I = rk U (A ∪ Y) := by
    rw [show rk V (insert f Y) = rk (center U I) (insert f Y) from
      retained _ (Set.insert_subset_insert sy)]
    exact pin_read sub hf span Y
  refine ⟨V,f,(paddedExclusion n _ _ (paddedExclusion n U I omitBoth).1).2,
    ⟨hf,keep,?_,?_⟩,?_⟩
  · intro X sx Y sy
    have l := read Y sy
    have r := read (X ∪ Y) (Set.union_subset sx sy)
    have comm : X ∪ (A ∪ Y) = A ∪ (X ∪ Y) := Set.union_left_comm _ _ _
    unfold overlap
    rw [keep X sx, Set.union_insert, comm]
    omega
  · intro C circuit avoid i hi
    exact (Set.mem_insert_iff.mp (circuit_sub circuit hi)).resolve_left
      (fun eq ↦ avoid (eq ▸ hi))
  · have eq : nullity U B = nullity V B := by
      unfold nullity
      rw [keep B Set.Subset.rfl]
    exact eq.trans_le (nullity_univ V B)

end GroupOptimization.GeneralDeltaIP.Grid
