import GeneralDeltaChallenges.InteriorOpp
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.Binary.Projection

/-! # Flattening two projections in a series or spanning-grid witness -/

namespace GroupOptimization.GeneralDeltaIP.Interior

open Binary Relations Function Replication
open scoped Classical

private theorem flatten {E : Type} [Fintype E] (U : Space E) (S : Set E) (T : Set S) :
    ∃ (D : Set E) (e : D ≃ T),
      dual (project U D) = copies (dual (project (project U S) T)) e := by
  let f : T → E := fun j ↦ j.val.val
  have inj : Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  let D := Set.range f
  let _ : Fintype D := (fun s : Set E ↦ (inferInstance : Fintype s)) D
  let e : T ≃ D := Equiv.ofInjective f inj
  have proj : copies (project U D) e = project (project U S) T := by
    rw [copies,project,project,project,← Submodule.map_comp,← Submodule.map_comp]
    rfl
  have pair (x y : Bits D) :
      read (ZMod 2) e x ⬝ᵥ read (ZMod 2) e y = x ⬝ᵥ y :=
    e.sum_comp (fun i ↦ x i * y i)
  refine ⟨D,e.symm,?_⟩
  rw [← proj]
  ext w
  constructor
  · intro hw
    refine mem_copies.mpr ⟨read (ZMod 2) e w,mem_dual.mpr ?_,by ext; simp⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (pair x w).trans (mem_dual.mp hw _ hx)
  rintro ⟨y,hy,rfl⟩
  refine mem_dual.mpr fun x hx ↦ ?_
  rw [← pair,show read (ZMod 2) e (read (ZMod 2) e.symm y) = y by ext; simp]
  exact mem_dual.mp hy _ ⟨_,hx,rfl⟩

theorem seriesInside : SeriesInside := by
  rintro E I _ _ U S X ⟨T,r,onto,eq⟩
  obtain ⟨D,e,flat⟩ := flatten U S T
  exact ⟨D,r ∘ e,onto.comp e.surjective,by rw [flat,eq,copies_comp]⟩

theorem chordsInside : ChordsInside := by
  rintro E _ U S m ⟨T,a,z,eq,l,inj,hit⟩
  obtain ⟨D,e,flat⟩ := flatten U S T
  refine ⟨D,a ∘ e,z ∘ e,?_,e.symm ∘ l,e.symm.injective.comp inj,?_⟩
  · rw [flat,eq,copies,← LinearMap.range_comp]
    rfl
  intro i
  simpa only [join,comp_apply,Equiv.apply_symm_apply] using hit i

end GroupOptimization.GeneralDeltaIP.Interior
