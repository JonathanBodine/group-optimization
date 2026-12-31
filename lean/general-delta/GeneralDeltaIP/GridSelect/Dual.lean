import GeneralDeltaChallenges.GridCircuit
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.GridFree.Results
import GeneralDeltaIP.GridPoints.Basic

/-! # Circuits and complementary hyperplanes in the dual -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {C : Set E}

theorem nullity_add_dual_rank (U : Space E) (S : Set E) :
    nullity U S + rk (dual U) Sᶜ = rk (dual U) Set.univ := by
  have d := Padded.dual_rank (dual U) S
  rw [dual_dual,← rank_univ] at d
  have := Capacity.card U S
  unfold nullity
  omega

theorem nullity_univ (U : Space E) :
    nullity U Set.univ = rk (dual U) Set.univ := by
  simpa only [Set.compl_univ,rank_empty,add_zero] using nullity_add_dual_rank U Set.univ

theorem overlap_add_nullity (U : Space E) (A : Set E) :
    overlap U A Aᶜ + nullity U A = rk (dual U) A := by
  have le := Capacity.subadd U A Aᶜ
  have d := Padded.dual_rank U A
  rw [← rank_univ] at d
  have := Capacity.card U A
  unfold overlap nullity
  rw [Set.union_compl_self] at le ⊢
  omega

omit [Fintype E] in
theorem Circuit.nonempty (h : Circuit U C) : C.Nonempty := by
  rcases C.eq_empty_or_nonempty with rfl | ne
  · have := h.dep
    rw [Set.ncard_empty] at this
    omega
  exact ne

theorem Circuit.card_eq (h : Circuit U C) : C.ncard = rk U C + 1 := by
  obtain ⟨i,hi⟩ := h.nonempty
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hi).2 rfl⟩
  have bound := Linking.mono U strict.1
  rw [h.minimal _ strict,Set.ncard_sdiff_singleton_of_mem hi] at bound
  have := h.dep
  omega

theorem Circuit.nullity_eq (h : Circuit U C) : nullity U C = 1 := by
  unfold nullity
  rw [h.card_eq]
  omega

theorem Circuit.nullity_insert (h : Circuit U C) (e : E) :
    1 ≤ nullity U (insert e C) ∧ nullity U (insert e C) ≤ 2 := by
  by_cases hit : e ∈ C
  · rw [Set.insert_eq_of_mem hit,h.nullity_eq]
    omega
  have lo := Linking.mono U (Set.subset_insert e C)
  have hi := Capacity.subadd U {e} C
  have one := Capacity.card U {e}
  rw [Set.singleton_union] at hi
  rw [Set.ncard_singleton] at one
  unfold nullity
  rw [Set.ncard_insert_of_notMem hit,h.card_eq]
  omega

theorem Circuit.cocut (h : Circuit U C) : Cocut (Binary.dual U) Set.univ C := by
  have dim := nullity_add_dual_rank U C
  rw [h.nullity_eq,add_comm] at dim
  refine ⟨Set.subset_univ _,?_,by rwa [Set.sdiff_eq,Set.univ_inter]⟩
  rw [Set.sdiff_eq,Set.univ_inter]
  apply Set.Subset.antisymm _ (sub_hull _ _)
  intro i hi
  change rk (Binary.dual U) (insert i Cᶜ) = rk (Binary.dual U) Cᶜ at hi
  intro hit
  have strict : C \ {i} ⊂ C := ⟨Set.sdiff_subset,fun le ↦ (le hit).2 rfl⟩
  have eq : (C \ {i})ᶜ = insert i Cᶜ := by ext; simp; tauto
  have full := nullity_add_dual_rank U (C \ {i})
  rw [nullity,h.minimal _ strict,eq,hi] at full
  omega

theorem circuitDual : CircuitDual := by
  intro E _ U C
  refine ⟨Circuit.cocut,fun co ↦ ?_⟩
  have dim := co.rank
  have flat := co.flat
  rw [Set.sdiff_eq,Set.univ_inter] at dim flat
  constructor
  · have eq := nullity_add_dual_rank U C
    unfold nullity at eq
    omega
  intro S strict
  obtain ⟨i,hi,out⟩ := Set.not_subset.mp strict.2
  have sub : Cᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr strict.1
  have lt : rk (dual U) Cᶜ < rk (dual U) Sᶜ := by
    refine lt_of_le_of_ne (Linking.mono _ sub) ?_
    intro eq
    have ins := Set.insert_subset (show i ∈ Sᶜ from out) sub
    have mem : i ∈ hull (dual U) Cᶜ := le_antisymm
      ((Linking.mono _ ins).trans_eq eq.symm) (Linking.mono _ (Set.subset_insert _ _))
    exact ((show hull (dual U) Cᶜ = Cᶜ from flat).subset mem) hi
  have eq := nullity_add_dual_rank U S
  have := Capacity.card U S
  unfold nullity at eq
  omega

end GroupOptimization.GeneralDeltaIP.Grid
