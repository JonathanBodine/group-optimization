import GeneralDeltaIP.DeviceLayer.Basic

/-! # Regularity of the triangle image on each layer -/

namespace GroupOptimization.GeneralDeltaIP.Device.Touch

open Relations Binary Function Replication
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {e : Fin 3 → E} {A B : Set E}

/-- On the layer where the first difference appears, complete the star by
copying a touched spoke to each missing position. The differences retained
in this layer depend only on the positions that were already present. -/
theorem Layer.first (inj : Injective e) (free : shift e ∈ U)
    (reg : Regular (padded U (touch e A) (touch e B)))
    (miss : ¬ ∃ i, e i ∈ A) {i : Fin 3} (hi : e i ∈ B) :
    Regular ((padded U (touch e A) (touch e B)).map ((keep B).comp (omitOne e))) := by
  obtain ⟨j,ne⟩ := exists_ne i
  have hit : e j ∈ touch e B := .inr ⟨⟨j,rfl⟩,i,hi,inj.ne ne⟩
  let π : E → E := fun v ↦ if v ∈ Set.range e ∧ v ∉ touch e B then e j else v
  have same (x : Bits E) : Set.EqOn (read (ZMod 2) π x) x (touch e B) := by
    intro v hv
    simp [π,hv]
  have fixed : shift e ∈ Block.center U (touch e A) := by
    refine Wing.mem_center_iff.mpr ⟨free,?_⟩
    rintro v (⟨out,_⟩ | ⟨_,l,hl,_⟩)
    · exact Set.indicator_of_notMem out _
    exact (miss ⟨l,hl⟩).elim
  let V := padded U (touch e A) (touch e B)
  have fullShift : shift e ∈ copies V π := by
    refine ⟨_,⟨_,fixed,rfl⟩,?_⟩
    funext v
    change (touch e B).indicator (shift e) (π v) = shift e v
    by_cases hv : v ∈ touch e B
    · simp [π,hv]
    by_cases hr : v ∈ Set.range e
    · rw [show π v = e j from ite_eq_left ⟨hr,hv⟩,Set.indicator_of_mem hit,
        shift_on,shift,Set.indicator_of_mem hr]
      rfl
    rw [show π v = v from ite_eq_right (fun h ↦ hr h.1),
      Set.indicator_of_notMem hv,shift,Set.indicator_of_notMem hr]
  let h := (keep B).comp (omitOne e)
  have eq : h.comp (read (ZMod 2) π) = h := by
    apply LinearMap.ext
    intro x
    exact Set.indicator_congr (agrees inj B (same x))
  have image : V.map h = ((copies V π).map (omitOne e)).map (keep B) := by
    rw [copies,← Submodule.map_comp,← Submodule.map_comp,eq]
  change Regular (V.map h)
  rw [image]
  exact Layer.restrict (starRegular _ e inj fullShift (regular π reg)) B

theorem layer_regular (inj : Injective e) (free : shift e ∈ U) (A B : Set E)
    (sub : A ⊆ B) (reg : Regular (padded U (touch e A) (touch e B))) :
    Regular ((padded U (touch e A) (touch e B)).map ((keep B).comp (omitOne e))) := by
  by_cases early : ∃ i, e i ∈ A
  · obtain ⟨i,hi⟩ := early
    rw [Submodule.map_comp]
    exact Layer.restrict (Layer.after inj sub reg hi) B
  by_cases hit : ∃ i, e i ∈ B
  · obtain ⟨i,hi⟩ := hit
    exact Layer.first inj free reg early hi
  exact Layer.before reg hit

end GroupOptimization.GeneralDeltaIP.Device.Touch
