import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.ExposedLinearFormsHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.PlaneLocalStructureHelpers
import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.SplitsAndComponents

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

section

theorem apexPieceDiameter_aux_project {E : Type} [Fintype E] (V : BinarySpace E)
    {D Y S T : Set E} (sub : S ⊆ Y) (sd : Y ⊆ D) (td : T ⊆ D)
    (ht : Disjoint T Y) (split : Splits (proj V D) (Subtype.val ⁻¹' Y)) :
    Splits (proj V (S ∪ T)) (Subtype.val ⁻¹' S) := by
  apply (exposedLinearForms_aux_split _ _).mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,eq⟩ := (exposedLinearForms_aux_split _ _).mp split
    (read (ZMod 2) (Subtype.val : D → E) x) ⟨x,hx,rfl⟩
  refine ⟨u,hu,funext fun e ↦ ?_⟩
  have he := congrFun eq ⟨e.val,Set.union_subset (sub.trans sd) td e.property⟩
  have iff : e.val ∈ Y ↔ e.val ∈ S := ⟨fun h ↦ e.property.resolve_right
    (Set.disjoint_right.mp ht h),fun h ↦ sub h⟩
  simp only [Set.indicator,Set.mem_preimage,iff,read,LinearMap.coe_mk,
    AddHom.coe_mk] at he ⊢
  exact he

variable {p b α p' : ℕ} {A : Central p b α}

theorem apexPieceDiameter_aux_subsplit {E : Type} [Fintype E]
    (V : BinarySpace E) {D B Y : Set E} (sub : B ⊆ D)
    (hs : Splits (proj V D) (Subtype.val ⁻¹' Y)) :
    Splits (proj V B) (Subtype.val ⁻¹' Y) := by
  let T := (Subtype.val : D → E) ⁻¹' B
  have cut := (((splitsAndComponents _).1 _ hs).2 T).1
  apply (exposedLinearForms_aux_split _ _).mpr
  rintro _ ⟨x,hx,rfl⟩
  let xD := read (ZMod 2) (Subtype.val : D → E) x
  obtain ⟨_,⟨u,hu,rfl⟩,eq⟩ := (exposedLinearForms_aux_split _ _).mp cut
    (read (ZMod 2) (Subtype.val : T → D) xD) ⟨xD,⟨x,hx,rfl⟩,rfl⟩
  refine ⟨u,hu,funext fun e ↦ ?_⟩
  have he := congrFun eq ⟨⟨e.val,sub e.property⟩,e.property⟩
  simp only [xD,Set.indicator,Set.mem_preimage,read,LinearMap.coe_mk,AddHom.coe_mk] at he ⊢
  exact he

end
end GroupOptimization.DeltaModularIP
end
