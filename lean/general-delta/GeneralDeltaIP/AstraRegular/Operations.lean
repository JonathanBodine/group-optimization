import GeneralDeltaChallenges.AstraRegularReadout
import GeneralDeltaIP.RepairDisplay.Results
import GeneralDeltaIP.GroupLaws.Basic
import GeneralDeltaIP.Sum.Basic

/-! # Readout operations preserve pair generation -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Readout

open Binary Relations PairRepair Module Function Block Replication
open scoped Classical

variable {E I M N : Type}

open Wing

theorem change_marks {T : Relations.Rel E M} (gen : PairGen T)
    (h : Bits M →ₗ[ZMod 2] Bits N) (le : ∀ z, wt (h z) ≤ wt z) :
    PairGen (T.map (change E h)) := by
  intro D
  have eq : attainable (T.map (change E h)) D = (attainable T D).map h := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨⟨y,hy,rfl⟩,zero⟩ := mem_center_iff.mp hx
      refine ⟨_,⟨y,mem_center_iff.mpr ⟨hy,?_⟩,rfl⟩,rfl⟩
      rintro _ ⟨i,hi,rfl⟩
      exact zero _ ⟨i,hi,rfl⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨mem,pins⟩ := mem_center_iff.mp hx
    refine ⟨_,mem_center_iff.mpr ⟨⟨x,mem,rfl⟩,?_⟩,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    exact pins _ ⟨i,hi,rfl⟩
  rw [eq]
  apply Submodule.map_le_iff_le_comap.mpr
  refine (gen D).trans (Submodule.span_le.mpr ?_)
  intro y hy
  exact Submodule.subset_span ⟨⟨y,hy.1,rfl⟩,(le _).trans hy.2⟩

theorem drop [Fintype M] {T : Relations.Rel E M} (gen : PairGen T)
    (i : N → M) (inj : Injective i) : PairGen (T.map (change E (read (ZMod 2) i))) :=
  change_marks gen _ (fun _ ↦ Set.ncard_le_ncard_of_injOn i (fun _ h ↦ h) inj.injOn)

theorem split (S : Relations.Rel E M) (T : Relations.Rel I N) (D : Set (E ⊕ I)) :
    attainable (product S T) D =
    directSum (attainable S (Sum.inl ⁻¹' D)) (attainable T (Sum.inr ⁻¹' D)) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨left,right⟩,zero⟩ := mem_center_iff.mp hx
    refine mem_directSum.mpr ⟨⟨_,mem_center_iff.mpr ⟨left,?_⟩,rfl⟩,⟨_,mem_center_iff.mpr
      ⟨right,?_⟩,rfl⟩⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact zero _ ⟨.inl i,hi,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    exact zero _ ⟨.inr i,hi,rfl⟩
  intro hz
  obtain ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩ := mem_directSum.mp hz
  obtain ⟨mx,zx⟩ := mem_center_iff.mp hx
  obtain ⟨my,zy⟩ := mem_center_iff.mp hy
  let w := Sum.elim (Sum.elim (phys E M x) (phys I N y)) (Sum.elim (marks E M x) (marks I N y))
  have mem : w ∈ product S T := by
    refine ⟨?_,?_⟩
    · change read (ZMod 2) (Sum.map Sum.inl Sum.inl) w ∈ S
      rw [show read (ZMod 2) (Sum.map Sum.inl Sum.inl) w = x from
        funext fun i ↦ by cases i <;> rfl]
      exact mx
    change read (ZMod 2) (Sum.map Sum.inr Sum.inr) w ∈ T
    rw [show read (ZMod 2) (Sum.map Sum.inr Sum.inr) w = y from
      funext fun i ↦ by cases i <;> rfl]
    exact my
  refine ⟨w,mem_center_iff.mpr ⟨mem,?_⟩,?_⟩
  · rintro _ ⟨(i|j),h,rfl⟩
    · exact zx _ ⟨i,h,rfl⟩
    exact zy _ ⟨j,h,rfl⟩
  funext i
  cases i with
  | inl a => exact congrFun ex a
  | inr a => exact congrFun ey a

theorem generated_sum [Fintype M] [Fintype N] {A : Space M} {B : Space N}
    (a : Generated A) (b : Generated B) : Generated (directSum A B) := by
  let W := Submodule.span (ZMod 2) (light (directSum A B))
  let l := (joinWords (ZMod 2) M N).comp (LinearMap.inl _ _ _)
  let r := (joinWords (ZMod 2) M N).comp (LinearMap.inr _ _ _)
  have left : A ≤ W.comap l := by
    refine a.trans (Submodule.span_le.mpr ?_)
    intro x hx
    have sub : support (l x) ⊆ Sum.inl '' support x := by
      rintro (i|j) h
      · exact ⟨i,h,rfl⟩
      exact (h rfl).elim
    exact Submodule.subset_span ⟨mem_directSum.mpr ⟨hx.1,B.zero_mem⟩,
      ((Set.ncard_le_ncard sub).trans Set.ncard_image_le).trans hx.2⟩
  have right : B ≤ W.comap r := by
    refine b.trans (Submodule.span_le.mpr ?_)
    intro x hx
    have sub : support (r x) ⊆ Sum.inr '' support x := by
      rintro (i|j) h
      · exact (h rfl).elim
      exact ⟨j,h,rfl⟩
    exact Submodule.subset_span ⟨mem_directSum.mpr ⟨A.zero_mem,hx.1⟩,
      ((Set.ncard_le_ncard sub).trans Set.ncard_image_le).trans hx.2⟩
  intro x hx
  obtain ⟨u,v⟩ := mem_directSum.mp hx
  have eq : x = l (x ∘ Sum.inl) + r (x ∘ Sum.inr) := by
    funext i
    cases i <;> simp [l,r,joinWords]
  exact eq.symm ▸ W.add_mem (left u) (right v)

theorem operations : Operations := by
  refine ⟨pinMarks,?_⟩
  intro E I M N _ _ _ _ S gen
  refine ⟨?_,?_,drop gen⟩
  · intro T other D
    rw [split]
    exact generated_sum (gen _) (other _)
  intro g
  have good := change_marks gen _ (collapse_wt g)
  exact ⟨good,fun D ↦ drop (pinMarks _ D good) _ Subtype.val_injective⟩

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Readout
