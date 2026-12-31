import GeneralDeltaChallenges.GridCocut
import GeneralDeltaIP.GridGoodFlat.Basic

/-! # Cocircuits as minimal nonempty restricted supports -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {F G C : Set E}

omit [Fintype E] in
theorem Cocut.nonempty (h : Cocut U F C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have rank := h.rank
    rw [Set.sdiff_empty] at rank
    omega
  exact ne

/-- Enlarge a nonspanning set to a hyperplane of the restriction. -/
theorem Flat.cocut_avoiding (flat : Flat U F) (sub : G ⊆ F) (lt : rk U G < rk U F) :
    ∃ C ⊆ F \ G, Cocut U F C := by
  let family := {A : Set E | G ⊆ A ∧ A ⊆ F ∧ rk U A < rk U F}
  obtain ⟨A,⟨ga,af,low⟩,best⟩ := Set.exists_max_image family Set.ncard family.toFinite
    ⟨G,Set.Subset.rfl,sub,lt⟩
  have closed : Flat U A := by
    have top : rk U (hull U A) < rk U F := by rwa [rank_hull]
    exact (Set.eq_of_subset_of_ncard_le (sub_hull U A)
      (best _ ⟨ga.trans (sub_hull U A),flat.contains_hull af,top⟩)).symm
  obtain ⟨e,he,off⟩ := Set.not_subset.mp (show ¬ F ⊆ A from
    fun le ↦ low.not_ge (Linking.mono U le))
  have full : rk U F ≤ rk U (insert e A) := by
    by_contra! bad
    have le := best _ ⟨ga.trans (Set.subset_insert e A),Set.insert_subset he af,bad⟩
    rw [Set.ncard_insert_of_notMem off] at le
    omega
  have hi := Capacity.subadd U A {e}
  have one := Capacity.card U {e}
  rw [Set.ncard_singleton] at one
  rw [Set.union_comm,Set.singleton_union] at hi
  have diff : F \ (F \ A) = A := by
    ext i
    have : i ∈ A → i ∈ F := fun h ↦ af h
    simp only [Set.mem_sdiff]
    tauto
  refine ⟨F \ A,fun i hi ↦ ⟨hi.1,fun gi ↦ hi.2 (ga gi)⟩,Set.sdiff_subset,?_,?_⟩
  · rwa [diff]
  · rw [diff]
    omega

/-- A word separating one point from the hyperplane separates its entire complement. -/
theorem Cocut.word (co : Cocut U F C) (flat : Flat U F) :
    ∃ x ∈ U, activeOn F x = C := by
  obtain ⟨e,he⟩ := co.nonempty
  have out (i : E) (hi : i ∈ C) : i ∉ hull U (F \ C) :=
    fun h ↦ ((show hull U (F \ C) = F \ C from co.flat).subset h).2 hi
  have ne := out e he
  rw [mem_hull] at ne
  push Not at ne
  obtain ⟨x,hx,nz⟩ := ne
  have zero (i : E) (hi : i ∈ F \ C) : x i = 0 :=
    congrFun (LinearMap.mem_ker.mp hx.2) ⟨i,hi⟩
  refine ⟨x,hx.1,Set.Subset.antisymm ?_ ?_⟩
  · rintro i ⟨hi,live⟩
    by_contra miss
    exact live (zero i ⟨hi,miss⟩)
  intro i hi
  refine ⟨co.sub hi,fun z ↦ nz ?_⟩
  have sub : insert i (F \ C) ⊆ F := Set.insert_subset (co.sub hi) Set.sdiff_subset
  have rank : rk U (insert i (F \ C)) = rk U F := by
    have rise : rk U (insert i (F \ C)) ≠ rk U (F \ C) := out i hi
    have lo := Linking.mono U (Set.subset_insert i (F \ C))
    have up := Linking.mono U sub
    have eq := co.rank
    omega
  have member := (flat.hull_eq_of_rank sub rank).symm.subset (co.sub he)
  apply (mem_hull U _ _).mp member x
  refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
  funext j
  change x j.val = 0
  rcases j.property with eq | hj
  · rwa [eq]
  exact zero _ hj

theorem coSupport : CoSupport := by
  intro E _ U F flat
  refine ⟨?_,fun _ co ↦ co.word flat,?_⟩
  · intro pos
    obtain ⟨C,_,co⟩ := flat.cocut_avoiding (Set.empty_subset F) (by rwa [rank_empty])
    exact ⟨C,co⟩
  rintro x hx ⟨i,hi,live⟩
  let G := F \ activeOn F x
  have pin : x ∈ center U G := by
    refine ⟨hx,LinearMap.mem_ker.mpr ?_⟩
    funext j
    change x j.val = 0
    by_contra nz
    exact j.property.2 ⟨j.property.1,nz⟩
  have sub : G ⊆ F := Set.sdiff_subset
  have lt : rk U G < rk U F := by
    refine lt_of_le_of_ne (Linking.mono U sub) ?_
    intro eq
    exact live ((mem_hull U G i).mp ((flat.hull_eq_of_rank sub eq).symm.subset hi) x pin)
  obtain ⟨C,avoids,co⟩ := flat.cocut_avoiding sub lt
  refine ⟨C,?_,co⟩
  intro j hj
  by_contra miss
  exact (avoids hj).2 ⟨(avoids hj).1,miss⟩

end GroupOptimization.GeneralDeltaIP.Grid
