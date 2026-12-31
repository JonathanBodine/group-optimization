import GeneralDeltaChallenges.TerminalSlack

/-! # Finding a private neighbor by double counting

If every neighbor occurred twice, the number of incidences would be
at least twice the neighborhood size. Each source contributes two,
contradicting strict neighborhood growth.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset
open scoped Classical

theorem leaf : Leaf := by
  intro V _ U N slack ne two
  by_contra! repeat_hit
  let count (u v : V) : ℕ := if v ∈ N u then 1 else 0
  have row (u : V) (hu : u ∈ U.toFinset) : ∑ v, count u v = 2 := by
    rw [← two u (Set.mem_toFinset.mp hu),Set.ncard_eq_toFinset_card]
    simp [count]
  have col (v : V) (hv : v ∈ (hood N U).toFinset) :
      2 ≤ ∑ u ∈ U.toFinset, count u v := by
    obtain ⟨u,hu,edge⟩ := Set.mem_toFinset.mp hv
    obtain ⟨x,hx,next,other⟩ := repeat_hit u hu v edge
    have sub : {x,u} ⊆ U.toFinset :=
      insert_subset (Set.mem_toFinset.mpr hx) (singleton_subset_iff.mpr (Set.mem_toFinset.mpr hu))
    have le := sum_le_sum_of_subset sub (f := fun j ↦ count j v)
    rw [sum_insert (by simpa using other),sum_singleton] at le
    simpa [count,edge,next] using le
  have all := (sum_le_sum col).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_comm,sum_congr rfl row,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at all
  have large : U.toFinset.card + 1 ≤ (hood N U).toFinset.card := by
    simpa only [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Set.toFinset_card]
      using slack U Set.Subset.rfl ne
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
