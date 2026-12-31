import GeneralDeltaChallenges.RelationOpening
import GeneralDeltaIP.TestPivot.Basic
import GeneralDeltaIP.Binary.CutOrder
import GeneralDeltaIP.Sum.Basic

/-! # Attaching the untouched side of a separating cut

Every mark lies on the opened side. Pins on the other side impose
no additional restrictions on mark outputs in the direct sum.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Binary Module
open scoped Classical

private theorem attainable_cut {E M : Type} (T W : Rel E M) {S : Set (E ⊕ M)}
    (all : Set.range Sum.inr ⊆ S) (D : Set E) :
    attainable (cutSum S (project W S) (project T Sᶜ)) D =
      attainable W (D ∩ Sum.inl ⁻¹' S) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_pinned.mp hx
    obtain ⟨w,hw,eq⟩ := mem_project.mp (mem_cutSum.mp mem).1
    have agree (i) (hi : i ∈ S) : w i = x i := congrFun eq ⟨i,hi⟩
    exact ⟨w,mem_pinned.mpr ⟨hw,fun d hd ↦ (agree _ hd.2).trans (pin d hd.1)⟩,
      funext fun m ↦ agree _ (all ⟨m,rfl⟩)⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨mem,pin⟩ := mem_pinned.mp hw
  refine ⟨S.indicator w,mem_pinned.mpr ⟨mem_cutSum.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · exact mem_project.mpr ⟨w,mem,funext fun i ↦ (Set.indicator_of_mem i.property w).symm⟩
  · exact mem_project.mpr ⟨0,T.zero_mem,funext fun i ↦
      (Set.indicator_of_notMem (show i.val ∉ S from i.property) w).symm⟩
  · intro d hd
    by_cases h : Sum.inl d ∈ S
    · exact (Set.indicator_of_mem h w).trans (pin d ⟨hd,h⟩)
    exact Set.indicator_of_notMem h w
  exact funext fun m ↦ Set.indicator_of_mem (all ⟨m,rfl⟩) w

theorem attach : Attach := by
  intro E M _ _ T W R a b le sep gen bound
  obtain ⟨S,all,dis,order⟩ := sep
  refine ⟨cutSum S (project W S) (project T Sᶜ),?_,?_,?_⟩
  · intro x hx
    exact mem_cutSum.mpr ⟨mem_project.mpr ⟨x,le hx,rfl⟩,mem_project.mpr ⟨x,hx,rfl⟩⟩
  · rw [finrank_cutSum]
    calc
      _ ≤ finrank (ZMod 2) (project T S) + b + finrank (ZMod 2) (project T Sᶜ) :=
        Nat.add_le_add_right (bound S dis) _
      _ = cutOrder T S + finrank (ZMod 2) T + b := by
        rw [add_right_comm,← cutOrder_add_finrank]
      _ ≤ finrank (ZMod 2) T + (a + b) := by omega
  intro D
  rw [attainable_cut T W all]
  exact gen _ (Set.disjoint_left.mpr fun d hd hr ↦
    Set.disjoint_left.mp dis hd.2 ⟨d,hr,rfl⟩)

end GroupOptimization.GeneralDeltaIP.Relations
