import GeneralDeltaIP.OddRemnants.Basic

/-! # Covering all except one port per odd residual set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A : Finset U} {B : Finset (Finset U)}

theorem Remnants.defects (h : Remnants E A B) :
    ∃ X ⊆ A, X.card ≤ B.card ∧ Pairs E (A \ X) := by
  induction B using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    simpa using h.2.2
  | @insert S B hs ih =>
    have inS := mem_insert_self S B
    obtain ⟨sub,flex⟩ := h.1 S inS
    obtain ⟨x,hx⟩ := flex.1
    have inside {T} (m : T ∈ B) : T ∈ insert S B := mem_insert_of_mem m
    have free {T} (m : T ∈ B) : Disjoint S T :=
      (h.2.1 S inS T (inside m) (fun e ↦ hs (e.symm ▸ m))).1
    have smaller : Remnants E (A \ S) B := by
      refine ⟨fun T m ↦ ⟨subset_sdiff.mpr ⟨(h.1 T (inside m)).1,(free m).symm⟩,
        (h.1 T (inside m)).2⟩,fun T m R n ↦ h.2.1 T (inside m) R (inside n),?_⟩
      rw [sdiff_sdiff_left]
      simpa only [biUnion_insert,id_eq] using h.2.2
    obtain ⟨Y,le,size,ready⟩ := ih smaller
    refine ⟨insert x Y,insert_subset (sub hx) (le.trans sdiff_subset),?_,?_⟩
    · rw [card_insert_of_notMem hs]
      exact (card_insert_le ..).trans (Nat.succ_le_succ size)
    have eq : A \ insert x Y = S.erase x ∪ ((A \ S) \ Y) := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_union,mem_erase]
      by_cases h : y ∈ S
      · have out : y ∉ Y := fun e ↦ (mem_sdiff.mp (le e)).2 h
        simp [h,out,sub h]
      have ne : y ≠ x := fun e ↦ h (e ▸ hx)
      simp [h,ne]
    rw [eq]
    exact (flex.2.2.2 x hx).join ready (disjoint_left.mpr fun _ m n ↦
      (mem_sdiff.mp (mem_sdiff.mp n).1).2 (mem_of_mem_erase m))

end GroupOptimization.GeneralDeltaIP.Flow
