import GeneralDeltaIP.Trace.Basic

/-! # Projection and section on the left side of a trace gluing -/

namespace GroupOptimization.GeneralDeltaIP.Trace

open Replication

variable {K X Y Z : Type} [Field K]

/-- Identify the original labels with the left shore of the disjoint union. -/
noncomputable def inlEquiv (X Y : Type) : X ≃ Set.range (Sum.inl : X → X ⊕ Y) :=
  Equiv.ofInjective _ Sum.inl_injective

variable (A : Side K X Z) (B : Side K Y Z)

theorem project_glue_inl :
    copies (Binary.project (glue A B) (Set.range Sum.inl)) (inlEquiv X Y) = A.space := by
  change copies (copies (glue A B) Subtype.val) (inlEquiv X Y) = _
  rw [copies_comp]
  exact copies_glue_inl A B

theorem section_glue_inl :
    copies (Binary.sectionSpace (glue A B) (Set.range Sum.inl)) (inlEquiv X Y) =
      A.privateSpace := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,hu,hz,rfl⟩ := Binary.mem_sectionSpace.mp hy
    have hr : u ∘ Sum.inr = (0 : Y → K) := by
      funext j
      exact congrFun hz ⟨.inr j,by simp⟩
    obtain ⟨hx,_,he⟩ := mem_glue.mp hu
    rw [hr,map_zero] at he
    exact mem_privateSpace.mpr ⟨hx,he⟩
  · intro hx
    refine ⟨_,Binary.mem_sectionSpace.mpr ⟨_,(mem_glue_left A B x).mpr hx,?_,rfl⟩,rfl⟩
    funext j
    rcases j with ⟨i | j,hj⟩
    · exact (hj ⟨i,rfl⟩).elim
    · rfl

end GroupOptimization.GeneralDeltaIP.Trace
