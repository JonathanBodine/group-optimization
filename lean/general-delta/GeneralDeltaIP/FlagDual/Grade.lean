import GeneralDeltaIP.Flags.Grade

/-! # Duality of complementary layers

Inside B, taking the section on B ∖ A after projection to B is dual
to projecting a section on B. Retain the original labels when reading
the latter space as a layer of the complementary flag.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary Replication

variable {ι : Type} {A B : Set ι}

private theorem project_section_eq {K : Type} [Field K] (V : Submodule K (ι → K)) :
    project (sectionSpace V B) {i : B | i.val ∉ A} =
      copies (grade V Bᶜ Aᶜ)
        (fun i : ↥{j : B | j.val ∉ A} ↦ ⟨i.val.val,i.property,fun h ↦ h i.val.property⟩) := by
  ext y
  constructor
  · intro hy
    obtain ⟨v,hv,rfl⟩ := mem_project.mp hy
    obtain ⟨x,hx,hB,rfl⟩ := mem_sectionSpace.mp hv
    exact mem_copies.mpr ⟨restrictCoords K (Aᶜ \ Bᶜ) x,
      mem_grade.mpr ⟨x,hx,fun i hi ↦ congrFun hB ⟨i,hi⟩,fun _ ↦ rfl⟩,rfl⟩
  intro hy
  obtain ⟨v,hv,rfl⟩ := mem_copies.mp hy
  obtain ⟨x,hx,hB,he⟩ := mem_grade.mp hv
  refine mem_project.mpr ⟨_,mem_sectionSpace.mpr
    ⟨x,hx,funext fun i ↦ hB _ i.property,rfl⟩,?_⟩
  exact funext fun i ↦ he ⟨i.val.val,i.property,fun h ↦ h i.val.property⟩

theorem regular_grade_of_dual [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
    (hAB : A ⊆ B) (h : Regular (grade (dual U) Bᶜ Aᶜ)) :
    Regular (grade U A B) := by
  classical
  rw [grade_eq_section_project U hAB]
  apply Replication.regular
  rw [← regular_dual_iff, dual_sectionSpace, dual_project, project_section_eq]
  exact Replication.regular _ h

end GroupOptimization.GeneralDeltaIP.Flag
