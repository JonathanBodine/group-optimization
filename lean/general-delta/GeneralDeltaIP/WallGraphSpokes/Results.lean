import GeneralDeltaChallenges.WallGraphCompass

/-! # Grounding the exterior endpoints of compass edges -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Compass
open scoped Classical

variable {V : Type} {A P : Set V}

private theorem vertex_inside (A : Set V) (v : V) :
    vertex A v ∈ ({none} : Set (Option A))ᶜ ↔ v ∈ A := by
  by_cases hv : v ∈ A <;> simp [vertex,hv]

private theorem vertex_bij (A : Set V) : Set.BijOn (vertex A) A {none}ᶜ := by
  refine ⟨fun v hv ↦ (vertex_inside A v).mpr hv,?_,?_⟩
  · intro v hv w hw eq
    simp [vertex,hv,hw] at eq
    exact eq
  rintro (_|v) hv
  · exact (hv rfl).elim
  exact ⟨v.val,v.property,by simp [vertex,v.property]⟩

private theorem vertex_image (sub : P ⊆ A) :
    vertex A '' P = some '' ((Subtype.val : A → V) ⁻¹' P) := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,sub hv⟩,hv,by simp [vertex,sub hv]⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨v.val,hv,by simp [vertex,v.property]⟩

theorem addSpokes_of_copy (transfer : CopyCompass) : AddSpokes := by
  intro M V _ _ a b X D A P n zone flat
  let J := {e | hit a b A e ∧ a e ∈ A ∪ D ∧ b e ∈ A ∪ D}
  let j : J → M := Subtype.val
  let c := vertex A ∘ a ∘ j
  let d := vertex A ∘ b ∘ j
  have copy : Copy a b A c d {none}ᶜ (vertex A) j := by
    refine ⟨vertex_bij A,?_,?_,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
    · intro e he
      have keep : e ∈ J := ⟨.inl he.1,.inl he.1,.inl he.2⟩
      exact ⟨⟨e,keep⟩,⟨(vertex_inside A _).mpr he.1,(vertex_inside A _).mpr he.2⟩,rfl⟩
    intro k hk
    exact ⟨(vertex_inside A _).mp hk.1,(vertex_inside A _).mp hk.2⟩
  refine ⟨J,inferInstance,j,Subtype.val_injective,fun k ↦ k.property,?_,?_⟩
  · intro e he
    have touch : hit a b A e := he.imp (fun h ↦ h.1) (fun h ↦ h.1)
    exact ⟨⟨e,touch,zone.exit e he⟩,rfl⟩
  have moved := transfer a b A c d _ _ _ copy P n flat
  rw [vertex_image zone.boundary] at moved
  exact moved

end GroupOptimization.GeneralDeltaIP.WallGraph
