import GeneralDeltaChallenges.Block
import GeneralDeltaIP.Binary.CutOrder

/-! # Clearing the private slots of whole blocks

On a union of fibers each private word is supported entirely on one
shore. Sum the words on that shore to prescribe its private entries.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Function Binary
open scoped Classical

variable {ι C : Type} [Fintype C] {p : ι → C} {S I : Set ι}
    {U : Submodule (ZMod 2) (ι → ZMod 2)}

theorem Pivots.clear_on (hp : Pivots U p I) (hs : Whole p S) (x : ι → ZMod 2) :
    ∃ z, z ∈ U ∧ support z ⊆ S ∧ ∀ i ∈ S ∩ I, z i = x i := by
  choose y hy using fun c ↦ (hp c x).exists
  let T := univ.filter fun c ↦ fiber p c ⊆ S
  refine ⟨∑ c ∈ T, y c,U.sum_mem fun c _ ↦ (hy c).1,?_,?_⟩
  · intro i hi
    by_contra hn
    apply hi
    simp only [Finset.sum_apply]
    exact sum_eq_zero fun c hc ↦ by_contra fun h ↦
      hn ((mem_filter.mp hc).2 ((hy c).2.1 h))
  intro i hi
  have mem : p i ∈ T :=
    mem_filter.mpr ⟨mem_univ _,fun _ hj ↦ hs (Eq.symm hj) hi.1⟩
  simp only [Finset.sum_apply]
  rw [sum_eq_single_of_mem (p i) mem]
  · exact (hy (p i)).2.2 i ⟨rfl,hi.2⟩
  exact fun c _ ne ↦ by_contra fun h ↦ ne (Eq.symm ((hy c).2.1 h))

namespace Pivots

/-- The private coordinates visible on a shore, indexed by the original
labels in the intersection. -/
def slots (S I : Set ι) : (S → ZMod 2) →ₗ[ZMod 2] (↥(S ∩ I) → ZMod 2) where
  toFun x i := x ⟨i.val,i.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem slots_section (hp : Pivots U p I) (hs : Whole p S) :
    (sectionSpace U S).map (slots S I) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  obtain ⟨x,_,hx⟩ := exists_zero_extension (S ∩ I) y
  obtain ⟨z,hz,sub,he⟩ := hp.clear_on hs x
  refine ⟨_,mem_sectionSpace.mpr ⟨z,hz,?_,rfl⟩,?_⟩
  · exact funext fun i ↦ by_contra fun hn ↦ i.property (sub hn)
  exact funext fun i ↦ (he _ i.property).trans (congrFun hx i)

theorem section_center (U : Submodule (ZMod 2) (ι → ZMod 2)) (S I : Set ι) :
    sectionSpace (center U I) S = sectionSpace U S ⊓ LinearMap.ker (slots S I) := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,⟨hx,hk⟩,hz,rfl⟩ := mem_sectionSpace.mp hy
    exact ⟨mem_sectionSpace.mpr ⟨x,hx,hz,rfl⟩,LinearMap.mem_ker.mpr
      (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hk) ⟨i,i.property.2⟩)⟩
  rintro ⟨hy,hk⟩
  obtain ⟨x,hx,hz,rfl⟩ := mem_sectionSpace.mp hy
  refine mem_sectionSpace.mpr ⟨x,⟨hx,LinearMap.mem_ker.mpr ?_⟩,hz,rfl⟩
  funext i
  by_cases hi : i.val ∈ S
  · exact congrFun (LinearMap.mem_ker.mp hk) ⟨i,hi,i.property⟩
  exact congrFun hz ⟨i,hi⟩

theorem project_center (hp : Pivots U p I) (hs : Whole p S) :
    project (center U I) S = project U S ⊓ LinearMap.ker (slots S I) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hk⟩,rfl⟩
    exact ⟨mem_project.mpr ⟨x,hx,rfl⟩,LinearMap.mem_ker.mpr
      (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hk) ⟨i,i.property.2⟩)⟩
  rintro ⟨⟨x,hx,rfl⟩,hk⟩
  have whole : Whole p Sᶜ := fun _ _ h hi hj ↦ hi (hs h.symm hj)
  obtain ⟨z,hz,sub,he⟩ := hp.clear_on whole x
  have zero (i : ι) (hi : i ∈ S) : z i = 0 := by_contra fun hn ↦ sub hn hi
  refine mem_project.mpr ⟨x - z,⟨U.sub_mem hx hz,LinearMap.mem_ker.mpr ?_⟩,?_⟩
  · funext i
    change x i - z i = 0
    apply sub_eq_zero.mpr
    by_cases hi : i.val ∈ S
    · exact (congrFun (LinearMap.mem_ker.mp hk) ⟨i,hi,i.property⟩).trans (zero _ hi).symm
    exact (he _ ⟨hi,i.property⟩).symm
  exact funext fun i ↦ show x i - z i = x i by rw [zero _ i.property,sub_zero]

end Pivots

end GroupOptimization.GeneralDeltaIP.Block
