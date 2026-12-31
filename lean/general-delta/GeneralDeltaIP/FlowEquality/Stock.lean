import GeneralDeltaIP.FlowEquality.Joint
import GeneralDeltaIP.FlowEquality.Many
import GeneralDeltaIP.FlowEquality.Negative

/-! # A maximal family of mixed reference pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset Module
open scoped Classical

theorem mixedBound : MixedBound := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack P Q Z low A joint mixed
  choose! a b c rep nz using (show ∀ x ∈ A, ∃ a b c, Representation P Q Z x a b c ∧ b ≠ 0
    from mixed)
  let R := fun x ↦ active f δ (b x)
  let F := fun x ↦ A.filter fun y ↦ ¬Disjoint (R y) (R x)
  have light (x) (m : x ∈ A) : (F x).card ≤ 20*guardCost (n+2+p) p := by
    obtain ⟨X,size,cut⟩ := activeCut f γ τ j s δ basis ns fixed pack low _ _ _ _ (rep x m)
    obtain ⟨d,varies,zero,live⟩ := many basis fixed (F x) b (Y := R x)
      (fun y h ↦ (mem_filter.mp h).2)
    obtain ⟨W,dim,lose⟩ := lostColumns f γ τ j s d X (R x) cut varies zero
    have sub : F x ⊆ A := filter_subset _ _
    have small := (joint.mono sub).loss W
      (fun y h ↦ lose _ _ _ _ (rep y (sub h)) (live y h))
    exact small.trans (dim.trans (Nat.mul_le_mul_left _ size))
  have bad (x) (m : x ∈ A) : Negative f (R x) :=
    activeNegative f γ τ j s δ basis fixed x _ _ _ (rep x m) (nz x m)
  exact sparse_pack pack A R F light bad fun x mx y _ _ no _ ↦
    by_contra fun h ↦ no (mem_filter.mpr ⟨mx,h⟩)

theorem removesMixing : RemovesMixing := by
  intro V I G _ _ _ w n p f γ τ j s δ basis ns fixed pack P Q Z low
  let F := univ.filter fun A ↦ Joint (space Z) P A ∧ ∀ x ∈ A, Mixed P Q Z x
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Joint]⟩⟩
  obtain ⟨A,m,max⟩ := exists_max_image F card non
  obtain ⟨_,joint,mix⟩ := mem_filter.mp m
  have size := mixedBound f γ τ j s δ basis ns fixed pack low A joint mix
  refine ⟨hull (space Z) P A,le_sup_left,?_,?_⟩
  · rw [joint.dim]
    exact Nat.add_le_add low (Nat.mul_le_mul_left _ size)
  intro x h bad
  have fresh : x ∉ A := fun hx ↦ h.left
    (Submodule.mem_sup_right (Submodule.subset_span ⟨x,hx,Or.inl rfl⟩))
  have le := max (insert x A) (mem_filter.mpr ⟨mem_univ _,joint.extend h,
    fun y m ↦ (mem_insert.mp m).elim (fun eq ↦ eq ▸ bad) (mix y)⟩)
  rw [card_insert_of_notMem fresh] at le
  omega

end GroupOptimization.GeneralDeltaIP.Flow.Equality
