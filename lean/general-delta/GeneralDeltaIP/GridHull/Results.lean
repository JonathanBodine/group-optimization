import GeneralDeltaChallenges.GridFlats
import GeneralDeltaIP.GridFree.Results
import GeneralDeltaIP.Saturation.Extension

/-! # Closure of a set of coordinates

A label lies in the hull exactly when its evaluation vanishes on the
pinned subspace. Pinning the entire hull therefore imposes no additional
equations. This gives both idempotence and rank preservation.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} (U : Space E)

theorem sub_hull (S : Set E) : S ⊆ hull U S := by
  intro i hi
  change rk U (insert i S) = rk U S
  rw [Set.insert_eq_of_mem hi]

variable [Fintype E]

theorem mem_hull (S : Set E) (i : E) :
    i ∈ hull U S ↔ ∀ x ∈ center U S, x i = 0 := by
  change rk U (insert i S) = rk U S ↔ _
  rw [rk,rk,Saturation.finrank_project_insert,Nat.add_eq_left,Submodule.finrank_eq_zero]
  constructor
  · intro eq x hx
    have mem := Submodule.mem_map_of_mem
      (f := (LinearMap.proj i : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2)) hx
    unfold center at mem
    rw [eq] at mem
    exact mem
  intro zero
  apply eq_bot_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact zero x hx

theorem hull_mono : Monotone (hull U) := by
  intro S T sub i hi
  apply (mem_hull U T i).mpr
  intro x hx
  exact (mem_hull U S i).mp hi x ⟨hx.1,LinearMap.mem_ker.mpr
    (funext fun j ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨j,sub j.property⟩)⟩

theorem center_hull (S : Set E) : center U (hull U S) = center U S := by
  apply le_antisymm
  · intro x hx
    exact ⟨hx.1,LinearMap.mem_ker.mpr
      (funext fun i ↦ congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,sub_hull U S i.property⟩)⟩
  intro x hx
  exact ⟨hx.1,LinearMap.mem_ker.mpr
    (funext fun i ↦ (mem_hull U S i).mp i.property x hx)⟩

theorem flat_hull (S : Set E) : Flat U (hull U S) := by
  unfold Flat
  ext i
  rw [mem_hull,center_hull,← mem_hull]

theorem rank_hull (S : Set E) : rk U (hull U S) = rk U S := by
  have h := Padded.dimension U (hull U S)
  rw [center_hull,← Padded.dimension U S] at h
  exact Nat.add_right_cancel h

theorem hull_center (D S : Set E) : hull (center U D) S = hull U (S ∪ D) := by
  ext i
  change rk (center U D) (insert i S) = rk (center U D) S ↔
    rk U (insert i (S ∪ D)) = rk U (S ∪ D)
  rw [← Set.insert_union,← Outside.pin_rank,← Outside.pin_rank]
  exact Nat.add_right_cancel_iff.symm

theorem flatFacts : FlatFacts := fun U ↦
  ⟨fun S ↦ ⟨sub_hull U S,flat_hull U S,rank_hull U S⟩,hull_mono U,mem_hull U,hull_center U⟩

end GroupOptimization.GeneralDeltaIP.Grid
