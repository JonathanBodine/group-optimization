import GeneralDeltaChallenges.GridBoundary
import GeneralDeltaIP.Trace.Basic

/-! # A cut order formula for a space glued along a common trace

On each shore the possible traces are exactly the intersection of
the localized images. The kernel is the direct sum of the two
supported private spaces.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Module Replication

variable {K X Y Z : Type} [Field K]

private def pinned (U : Submodule K (X → K)) (P : Set X) :=
  U ⊓ LinearMap.ker (restrictCoords K Pᶜ)

private theorem mem_pinned_glue {A : Trace.Side K X Z} {B : Trace.Side K Y Z}
    {S : Set (X ⊕ Y)} {u : X ⊕ Y → K} :
    u ∈ pinned (Trace.glue A B) S ↔
      u ∘ Sum.inl ∈ pinned A.space (Sum.inl ⁻¹' S) ∧
      u ∘ Sum.inr ∈ pinned B.space (Sum.inr ⁻¹' S) ∧
      A.trace (u ∘ Sum.inl) = B.trace (u ∘ Sum.inr) := by
  constructor
  · rintro ⟨mem,zero⟩
    obtain ⟨a,b,eq⟩ := Trace.mem_glue.mp mem
    have vanish := LinearMap.mem_ker.mp zero
    exact ⟨⟨a,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun vanish ⟨.inl i.val,i.property⟩)⟩,
      ⟨b,LinearMap.mem_ker.mpr (funext fun i ↦ congrFun vanish ⟨.inr i.val,i.property⟩)⟩,eq⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩,eq⟩
  refine ⟨Trace.mem_glue.mpr ⟨a,b,eq⟩, LinearMap.mem_ker.mpr ?_⟩
  funext i
  rcases i with ⟨x|y,hi⟩
  · exact congrFun (LinearMap.mem_ker.mp ha) ⟨x,hi⟩
  exact congrFun (LinearMap.mem_ker.mp hb) ⟨y,hi⟩

private theorem private_iff {A : Trace.Side K X Z} {P : Set X} {x : X → K} :
    x ∈ pinned A.privateSpace P ↔ x ∈ pinned A.space P ∧ A.trace x = 0 := by
  rw [pinned,pinned,Submodule.mem_inf,Trace.mem_privateSpace,Submodule.mem_inf]
  tauto

variable [Fintype X] [Fintype Y]

theorem section_glue_rank (A : Trace.Side K X Z) (B : Trace.Side K Y Z)
    (S : Set (X ⊕ Y)) :
    finrank K (sectionSpace (Trace.glue A B) S) =
      interaction A B (Sum.inl ⁻¹' S) (Sum.inr ⁻¹' S) +
      (finrank K (sectionSpace A.privateSpace (Sum.inl ⁻¹' S)) +
       finrank K (sectionSpace B.privateSpace (Sum.inr ⁻¹' S))) := by
  let P := Sum.inl ⁻¹' S
  let Q := Sum.inr ⁻¹' S
  let f := A.trace.comp (read K (Sum.inl : X → X ⊕ Y))
  let L := pinned (Trace.glue A B) S
  have image : L.map f = localized A P ⊓ localized B Q := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨a,b,eq⟩ := mem_pinned_glue.mp hu
      exact ⟨⟨_,a,rfl⟩,⟨_,b,eq.symm⟩⟩
    rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,eq⟩⟩
    exact ⟨Sum.elim x y,mem_pinned_glue.mpr ⟨hx,hy,eq.symm⟩,rfl⟩
  have ker : L ⊓ LinearMap.ker f =
      directSum (pinned A.privateSpace P) (pinned B.privateSpace Q) := by
    ext u
    rw [Submodule.mem_inf, mem_pinned_glue, LinearMap.mem_ker, mem_directSum,
      private_iff, private_iff]
    constructor
    · rintro ⟨⟨a,b,eq⟩,zero⟩
      exact ⟨⟨a,zero⟩,b,eq.symm.trans zero⟩
    rintro ⟨⟨a,za⟩,b,zb⟩
    exact ⟨⟨a,b,za.trans zb.symm⟩,za⟩
  have rank := finrank_map_add_finrank_inf_ker L f
  rw [image,ker,Binary.finrank_directSum] at rank
  simp only [finrank_sectionSpace_eq_finrank_inf_ker]
  exact rank.symm

omit [Fintype Y] in
private theorem order (U : Submodule K (X → K)) (P : Set X) :
    cutOrder U P + finrank K (sectionSpace U P) + finrank K (sectionSpace U Pᶜ) =
      finrank K U := by
  rw [cutOrder_add_finrank_sectionSpace,add_comm]
  have h := finrank_sectionSpace_add_finrank_project U Pᶜ
  rw [compl_compl] at h
  exact h

theorem boundaryOrder : BoundaryOrder := by
  intro K X Y Z _ _ _ _ A B S P Q
  have joined := order (Trace.glue A B) S
  rw [section_glue_rank,section_glue_rank,Trace.finrank_glue,
    Set.preimage_compl, Set.preimage_compl] at joined
  have left := order A.privateSpace P
  have right := order B.privateSpace Q
  unfold P Q at *
  omega

end GroupOptimization.GeneralDeltaIP.Grid
