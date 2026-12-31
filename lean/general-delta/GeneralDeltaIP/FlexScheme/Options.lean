import GeneralDeltaChallenges.FlexScheme

/-! # Extending local modifications to the ambient equations

Retain all coordinates outside the component. Only images of the local
change sets count toward overlap, since no other coordinates change.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Function Gain
open scoped Classical

variable {N n t b : ℕ} {e : Fin n → Fin N}

private theorem image_overlap {A : Fin t → Finset (Fin n)}
    (inj : Injective e) (bound : Overlap A b) :
    Overlap (fun j ↦ (A j).image e) b := by
  intro v
  by_cases mem : v ∈ Set.range e
  · obtain ⟨i,rfl⟩ := mem
    simpa only [mem_image,inj.eq_iff,exists_eq_right] using bound i
  have none (j) : v ∉ (A j).image e := fun h ↦
    mem (let ⟨i,_,hi⟩ := mem_image.mp h; ⟨i,hi⟩)
  simp [none]

theorem globalOptions : GlobalOptions := by
  rintro N n h k t b T U e F δ H comp pos large ⟨S,A,bound,mods,round⟩
  let rest := F.filter fun v ↦ v ∉ Set.range e
  refine ⟨fun i ↦ rest ∪ (S i).image e,fun i ↦ (A i).image e,
    image_overlap comp.inj bound,fun i ↦ ?_,?_⟩
  · obtain ⟨sub,modify⟩ := mods i
    constructor
    · refine union_subset (filter_subset _ _) ?_
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp (sub hj)).2
    intro x interior ker
    have localBox : Interior (positions e F) δ (x ∘ e) := by
      refine ⟨fun j hj ↦ interior.1 _ (fun mem ↦ hj (mem_filter.mpr ⟨mem_univ _,mem⟩)),?_⟩
      exact fun j hj ↦ interior.2 _ (mem_filter.mp hj).2
    obtain ⟨z,supp,load,hz,fix⟩ := modify _ localBox (comp.project _ ker)
    let y := Function.extend e z x
    have here (j) : y (e j) = z j := comp.inj.extend_apply z x j
    have away (v) (hv : v ∉ Set.range e) : y v = x v := extend_apply' _ _ _ hv
    refine ⟨y,?_,?_,comp.replace x y ker (by rw [show y ∘ e = z from funext here]; exact hz)
      away,?_⟩
    · intro v hv
      by_cases mem : v ∈ Set.range e
      · obtain ⟨j,rfl⟩ := mem
        exact (here j).trans (supp j fun hj ↦ hv (mem_union_right _ (mem_image_of_mem e hj)))
      exact (away v mem).trans (interior.1 _ fun h ↦
        hv (mem_union_left _ (mem_filter.mpr ⟨h,mem⟩)))
    · intro v
      by_cases mem : v ∈ Set.range e
      · obtain ⟨j,rfl⟩ := mem
        rw [here]
        exact load j
      rw [away v mem]
      by_cases hv : v ∈ F
      · exact ⟨pos.le.trans (interior.2 v hv).1,(interior.2 v hv).2.trans large⟩
      rw [interior.1 v hv]
      exact ⟨le_rfl,zero_le_one.trans large⟩
    intro v hv
    by_cases mem : v ∈ Set.range e
    · obtain ⟨j,rfl⟩ := mem
      exact (here j).trans (fix j fun hj ↦ hv (mem_image_of_mem e hj))
    exact away v mem
  intro i y hy
  apply round i
  intro j hj
  apply hy
  intro hit
  rcases mem_union.mp hit with old|new
  · exact (mem_filter.mp old).2 ⟨j,rfl⟩
  obtain ⟨l,hl,eq⟩ := mem_image.mp new
  exact hj (comp.inj eq ▸ hl)

end GroupOptimization.GeneralDeltaIP.Terrain
