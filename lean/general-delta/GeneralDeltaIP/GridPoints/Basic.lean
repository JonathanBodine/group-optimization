import GeneralDeltaIP.GridHull.Results

/-! # Points as singleton hulls

Every nonloop label in a rank-one flat generates it. A flat contains
all loops and is specified by the rank-one flats it contains.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F G P : Set E} {i j : E}

theorem Flat.contains_hull (flat : Flat U F) (sub : G ⊆ F) : hull U G ⊆ F :=
  (hull_mono U sub).trans (show hull U F = F from flat).subset

theorem points_mono (U : Space E) : Monotone (Points U) :=
  fun _ _ sub _ hp ↦ ⟨hp.1,hp.2.1,hp.2.2.trans (hull_mono U sub)⟩

theorem pts_mono (U : Space E) : Monotone (pts U) :=
  fun _ _ sub ↦ Set.ncard_le_ncard (points_mono U sub)

theorem rank_empty (U : Space E) : rk U ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using Capacity.card U ∅)

theorem rank_one_iff : rk U {i} = 1 ↔ i ∉ hull U ∅ := by
  change rk U {i} = 1 ↔ ¬ rk U (insert i ∅) = rk U ∅
  have le := Capacity.card U {i}
  rw [Set.ncard_singleton] at le
  rw [rank_empty,show insert i (∅ : Set E) = {i} by ext; simp]
  omega

theorem singleton_point (inside : i ∈ hull U F) (live : i ∉ hull U ∅) :
    hull U {i} ∈ Points U F :=
  ⟨flat_hull U _,(rank_hull U _).trans (rank_one_iff.mpr live),
    (flat_hull U _).contains_hull (Set.singleton_subset_iff.mpr inside)⟩

theorem point_eq_hull (hp : P ∈ Points U F) (hi : i ∈ P) (live : i ∉ hull U ∅) :
    hull U {i} = P := by
  have sub := Set.singleton_subset_iff.mpr hi
  apply Set.Subset.antisymm (Flat.contains_hull hp.1 sub)
  intro j hj
  change rk U (insert j {i}) = rk U {i}
  exact le_antisymm ((Linking.mono U (Set.insert_subset hj sub)).trans_eq
    (hp.2.1.trans (rank_one_iff.mpr live).symm)) (Linking.mono U (Set.subset_insert _ _))

theorem point_generator (hp : P ∈ Points U F) :
    ∃ i ∈ P, i ∉ hull U ∅ ∧ hull U {i} = P := by
  have no : ¬ P ⊆ hull U ∅ := by
    intro sub
    have le := Linking.mono U sub
    rw [hp.2.1,rank_hull,rank_empty] at le
    contradiction
  obtain ⟨i,hi,live⟩ := Set.not_subset.mp no
  exact ⟨i,hi,live,point_eq_hull hp hi live⟩

theorem hull_singleton_eq (same : ∀ x ∈ U, x i = x j) : hull U {i} = hull U {j} := by
  have mem {a b : E} (eq : ∀ x ∈ U, x a = x b) : hull U {a} ⊆ hull U {b} := by
    apply (flat_hull U _).contains_hull
    apply Set.singleton_subset_iff.mpr
    apply (mem_hull U _ _).mpr
    intro x hx
    rw [eq x hx.1]
    exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨b,rfl⟩
  exact Set.Subset.antisymm (mem same) (mem fun x hx ↦ (same x hx).symm)

theorem Flat.contains_of_points (hg : Flat U G) (sub : Points U F ⊆ Points U G) :
    F ⊆ G := by
  intro i hi
  by_cases loop : i ∈ hull U ∅
  · exact hg.contains_hull (Set.empty_subset G) loop
  have point := singleton_point (sub_hull U F hi) loop
  exact hg.contains_hull Set.Subset.rfl ((sub point).2.2 (sub_hull U {i} rfl))

end GroupOptimization.GeneralDeltaIP.Grid
