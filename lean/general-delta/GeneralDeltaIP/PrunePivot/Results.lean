import GeneralDeltaChallenges.PruneActive
import GeneralDeltaIP.Triangular.Active
import GeneralDeltaIP.BlockChoose.Results

/-! # A basis of the zero coordinates of a maximal active parameter -/

namespace GroupOptimization.GeneralDeltaIP.Prune

open Binary Relations Triangular Function Matrix
open scoped Classical

variable {E : Type} [Fintype E] {r : ℕ} {A : Matrix (Fin r) E ℤ}
    {x : Bits E} {t : Bits (Fin r)} {W : Set E}

namespace Pivots

/-- Choose an information set for the projection on S, on the original labels. -/
theorem coordinates (U : Space E) (S : Set E) :
    ∃ D ⊆ S, Identify U D ∧
      ∀ y ∈ U, Set.EqOn y 0 D → Set.EqOn y 0 S := by
  obtain ⟨I,_,priv⟩ := Block.choose_eq (project U S) Set.univ
  refine ⟨Subtype.val '' I,fun _ ⟨i,_,eq⟩ ↦ eq ▸ i.property,?_,?_⟩
  · intro z
    obtain ⟨w,hw,_,eq⟩ := (priv (z ∘ Subtype.val)).exists
    obtain ⟨y,hy,rfl⟩ := mem_project.mp hw
    refine ⟨y,hy,?_⟩
    rintro _ ⟨i,hi,rfl⟩
    exact eq i ⟨Set.mem_univ _,hi⟩
  intro y hy off
  have zero : restrictCoords (ZMod 2) S y = 0 := (priv 0).unique
    ⟨mem_project.mpr ⟨y,hy,rfl⟩,Set.subset_univ _,fun i hi ↦ off ⟨i,hi.2,rfl⟩⟩
    ⟨Submodule.zero_mem _,Set.subset_univ _,fun _ _ ↦ rfl⟩
  exact fun i hi ↦ congrFun zero ⟨i,hi⟩

/-- Maximize the zero set inside W while keeping the cycle and the
nonzero pairing. A second parameter in the pairing kernel cannot
cancel an extra entry without losing one of these zeros. -/
theorem maximal (active : Active A x t) (inside : support x ⊆ W) :
    ∃ S ⊆ W, ∃ v, Active A x v ∧ Set.EqOn (cocycle A v) 0 S ∧
      ∀ u, Set.EqOn (cocycle A u) 0 S → pairing A x u = 0 →
        Set.EqOn (cocycle A u) 0 W := by
  let family := {S : Set E | S ⊆ W ∧ support x ⊆ S ∧
    ∃ v, pairing A x v ≠ 0 ∧ Set.EqOn (cocycle A v) 0 S}
  have first : support x ∈ family :=
    ⟨inside,Set.Subset.rfl,t,active.nonzero,fun i hi ↦ active.apart i hi⟩
  obtain ⟨S,⟨sub,cover,v,hit,off⟩,best⟩ :=
    Set.exists_max_image family Set.ncard family.toFinite ⟨_,first⟩
  refine ⟨S,sub,v,⟨active.cycle,fun i hi ↦ off (cover hi),hit⟩,off,?_⟩
  intro u zero kill i hi
  by_contra nz
  have out : i ∉ S := fun h ↦ nz (zero h)
  have forced (w) (pair : pairing A x w ≠ 0) (same : Set.EqOn (cocycle A w) 0 S) :
      cocycle A w i ≠ 0 := by
    intro dead
    have larger : insert i S ∈ family := by
      refine ⟨Set.insert_subset hi sub,cover.trans (Set.subset_insert ..),w,pair,?_⟩
      rintro j (rfl | hj)
      · exact dead
      exact same hj
    exact (Set.ncard_lt_ncard (Set.ssubset_insert out)).not_ge (best _ larger)
  have add : cocycle A (v+u) = cocycle A v + cocycle A u := add_vecMul _ _ _
  apply forced (v+u) (by rwa [pairing_add_right,kill,add_zero])
  · rw [add]
    intro j hj
    rw [Pi.add_apply,off hj,zero hj,Pi.zero_apply,zero_add]
  · rw [add,Pi.add_apply]
    exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0) _ _ (forced v hit off) nz

end Pivots

theorem findPivot : FindPivot := by
  intro E _ r U A hl W bad
  obtain ⟨x,t,active,inside⟩ := exists_active_of_nonregular_project hl W bad
  obtain ⟨S,sub,v,ha,off,all⟩ := Pivots.maximal active inside
  obtain ⟨D,ds,ident,det⟩ := Pivots.coordinates (Binary.rowSpace A) S
  exact ⟨D,x,v,ha.cycle,inside,ha.apart,ha.nonzero,ds.trans sub,ident,
    off.mono ds,fun u hu ↦ all u (det _ (cocycle_mem A u) hu)⟩

end GroupOptimization.GeneralDeltaIP.Prune
