import GeneralDeltaChallenges.DeviceFeed
import GeneralDeltaIP.WingCost.Basic

/-! # Ordinary labels as independent identity devices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Relations
open scoped Classical

namespace Ordinary

variable {E : Type}

def graph (E : Type) : Relations.Rel E E :=
  LinearMap.ker (phys E E - marks E E)

theorem mem {v : Bits (E ⊕ E)} :
    v ∈ graph E ↔ phys E E v = marks E E v := by
  rw [graph,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]

theorem inputs : Inputs id id (graph E) := by
  refine ⟨?_,eq_top_iff.mpr ?_,?_⟩
  · intro A v hv
    apply mem.mpr
    funext i
    have eq : v (.inl i) = v (.inr i) := congrFun (mem.mp hv) i
    change ((Sum.elim id id) ⁻¹' A).indicator v (.inl i) =
      ((Sum.elim id id) ⁻¹' A).indicator v (.inr i)
    by_cases hi : i ∈ A <;> simp [hi,eq]
  · exact fun z _ ↦ ⟨Sum.elim z z,mem.mpr rfl,rfl⟩
  intro i
  simp

theorem pinned (P : Set E) (z : Bits E) :
    z ∈ attainable (graph E) P ↔ ∀ i ∈ P, z i = 0 := by
  constructor
  · rintro ⟨v,hv,rfl⟩ i hi
    obtain ⟨hv,off⟩ := Wing.mem_center_iff.mp hv
    rw [← mem.mp hv]
    exact off _ ⟨i,hi,rfl⟩
  intro off
  refine ⟨Sum.elim z z,Wing.mem_center_iff.mpr ⟨mem.mpr rfl,?_⟩,rfl⟩
  rintro _ ⟨i,hi,rfl⟩
  exact off _ hi

/-- A nonzero binary functional killed by a singleton pin is the
coordinate functional at that singleton. -/
theorem coordinate {a : Form E} {i : E} (ne : a ≠ 0)
    (off : ∀ z : Bits E, z i = 0 → a z = 0) : LinearMap.proj i = a := by
  obtain ⟨w,nw⟩ : ∃ w, a w ≠ 0 := by
    by_contra! all
    exact ne (LinearMap.ext all)
  have live : w i ≠ 0 := fun zero ↦ nw (off w zero)
  have same := (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y)
  apply LinearMap.ext
  intro z
  change z i = a z
  by_cases zero : z i = 0
  · exact zero.trans (off z zero).symm
  have h := off (z-w) (by rw [Pi.sub_apply,same _ _ zero live,sub_self])
  rw [map_sub,sub_eq_zero] at h
  exact (same _ _ zero nw).trans h.symm

theorem catalog : Catalog id (graph E) id LinearMap.proj := by
  refine ⟨fun i a ↦ ?_,fun _ _ eq _ ↦ eq⟩
  constructor
  · rintro ⟨ne,P,sub,eq⟩
    refine ⟨i,rfl,coordinate ne fun z hz ↦ ?_⟩
    apply LinearMap.mem_ker.mp
    rw [← eq,pinned]
    intro j hj
    rwa [show j = i from sub hj]
  rintro ⟨j,rfl,rfl⟩
  refine ⟨?_,{j},Set.Subset.rfl,?_⟩
  · intro zero
    exact one_ne_zero (α := ZMod 2) (DFunLike.congr_fun zero (1 : Bits E))
  ext z
  rw [pinned,LinearMap.mem_ker]
  simp

end Ordinary

theorem ordinary : Ordinary := by
  intro E inst U
  refine ⟨E,E,inst,inst,id,id,Ordinary.graph E,id,LinearMap.proj,
    Ordinary.inputs,Ordinary.catalog,fun z _ ↦ ⟨z,rfl⟩,?_⟩
  apply le_antisymm
  · exact fun z hz ↦ ⟨Sum.elim z z,⟨Ordinary.mem.mpr rfl,hz⟩,rfl⟩
  rintro _ ⟨v,⟨hv,hu⟩,rfl⟩
  rw [Ordinary.mem.mp hv]
  exact hu

end GroupOptimization.GeneralDeltaIP.Device
