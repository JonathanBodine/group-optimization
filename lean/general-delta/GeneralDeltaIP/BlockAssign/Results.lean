import GeneralDeltaChallenges.BlockLift
import GeneralDeltaIP.BlockChoose.Results
import GeneralDeltaIP.BlockClear.Results

/-! # Assigning blocks of order at most one

After clearing the private coordinates, a block has rank equal to its
order. A single live coordinate therefore detects every nonzero word
on a block of order one. Its representative in the simplification
decides which shore determines that block.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Binary Module

variable {ι C : Type} [Fintype ι] [Fintype C]
    {U : Submodule (ZMod 2) (ι → ZMod 2)} {p : ι → C} {I R : Set ι}

theorem Pivots.fiber_rank (hp : Pivots U p I) (c : C) :
    finrank (ZMod 2) (project (center U I) (fiber p c)) = cutOrder U (fiber p c) := by
  have whole : Whole p (fiber p c) := fun _ _ eq hi ↦ eq.symm.trans hi
  have rank := (clear_eq U p I _ hp whole).1
  rw [(hp c).card,← cutOrder_add_finrank_sectionSpace U] at rank
  exact Nat.add_right_cancel rank

private theorem determines_one {D : Set ι} (hr : Simplifies U R)
    (bound : finrank (ZMod 2) (project U D) ≤ 1) (A : Set R) :
    Determines U A D ∨ Determines U Aᶜ D := by
  classical
  by_cases h : Determines U A D
  · exact Or.inl h
  right
  unfold Determines at h
  push Not at h
  obtain ⟨x,hx,zero,i,hi,ne⟩ := h
  obtain ⟨j,hj,eq⟩ := (hr.cover i).resolve_left (fun all ↦ ne (all x hx))
  have outside : (⟨j,hj⟩ : R) ∈ Aᶜ := fun h ↦ ne ((eq x hx).trans (zero _ h))
  let r := restrictCoords (ZMod 2) D
  have live : r x ≠ 0 := fun e ↦ ne (congrFun e ⟨i,hi⟩)
  have span : Submodule.span (ZMod 2) {r x} = project U D := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_project.mpr ⟨x,hx,rfl⟩))
    rw [finrank_span_singleton live]
    exact bound
  intro y hy vanish k hk
  have mem : r y ∈ Submodule.span (ZMod 2) {r x} :=
    span.symm ▸ (show r y ∈ project U D from mem_project.mpr ⟨y,hy,rfl⟩)
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
  have prod : a * x i = 0 := (congrFun ha ⟨i,hi⟩).trans ((eq y hy).trans (vanish _ outside))
  have az : a = 0 := (mul_eq_zero.mp prod).resolve_right ne
  rw [az,zero_smul] at ha
  exact congrFun ha.symm ⟨k,hk⟩

theorem assigns_one {P : Set ι → Prop} (hp : Pivots U p I)
    (hr : Simplifies (center U I) R) (hb : Partition U P 1 p) (A : Set R) :
    Assigns (center U I) p A :=
  fun c ↦ determines_one hr ((hp.fiber_rank c).trans_le (hb c).1) A

end GroupOptimization.GeneralDeltaIP.Block
