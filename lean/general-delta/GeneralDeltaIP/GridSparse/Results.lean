import GeneralDeltaChallenges.GridCircuit
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.GridCount.Results
import GeneralDeltaIP.GridLoop.Results
import GeneralDeltaIP.GridPoints.Basic

/-! # A large-nullity suffix meeting a prescribed set in at most one rank -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Relations Mark Block
open scoped Classical

namespace Sparse

variable {E : Type} [Fintype E]

/-- Cover the labels by the rank-one flats and one additional flat for loops. -/
theorem group (V : Space E) (D : Set E) (a : ℕ)
    (many : (pts V D + 1) * a < D.ncard) :
    ∃ S ⊆ D, a < S.ncard ∧ rk V S ≤ 1 := by
  let G := insert (hull V ∅) (Points V D)
  let part := fun P : Set E ↦ (D ∩ P).toFinset
  have cover : D.toFinset ⊆ G.toFinset.biUnion part := by
    intro i hi
    have id := Set.mem_toFinset.mp hi
    by_cases loop : i ∈ hull V ∅
    · exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert _ _),
        Set.mem_toFinset.mpr ⟨id,loop⟩⟩
    exact mem_biUnion.mpr ⟨_,Set.mem_toFinset.mpr (Set.mem_insert_of_mem _
      (singleton_point (sub_hull V D id) loop)),Set.mem_toFinset.mpr ⟨id,sub_hull V {i} rfl⟩⟩
  by_contra! small
  have limit (P : Set E) (hp : P ∈ G.toFinset) : (part P).card ≤ a := by
    have low : rk V P ≤ 1 := by
      rcases Set.mem_toFinset.mp hp with rfl | point
      · rw [rank_hull,rank_empty]
        omega
      exact point.2.1.le
    change (D ∩ P).toFinset.card ≤ a
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact le_of_not_gt (fun gt ↦ (small _ Set.inter_subset_left gt).not_ge
      ((Linking.mono V Set.inter_subset_right).trans low))
  have bound := (card_le_card cover).trans (card_biUnion_le_card_mul G.toFinset part a limit)
  simp only [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at bound
  have size : G.ncard ≤ pts V D + 1 := Set.ncard_insert_le _ _
  exact many.not_ge (bound.trans (Nat.mul_le_mul_right _ size))

theorem enough {a α p r u d : ℕ} (big : 4 * (a+1) ≤ u) (small : 4 * α * (a+1) * r ≤ u)
    (bound : p ≤ α * r) (count : u ≤ d + 2) :
    (p+1)*a < d := by
  have scaled : 4 * (α*r*(a+1)) ≤ u := by
    rw [show 4 * (α*r*(a+1)) = 4 * α * (a+1) * r by ring]
    exact small
  have le := Nat.mul_le_mul_right (a+1) bound
  rw [Nat.mul_succ p] at le
  rw [Nat.add_mul,one_mul]
  omega

end Sparse

theorem sparseSuffix : SparseSuffix := by
  intro n a hn
  obtain ⟨α,pos,linear⟩ := density n hn
  refine ⟨4*α*(a+1),?_,?_⟩
  · have := Nat.mul_le_mul_left (4*α) (show 1 ≤ a+1 by omega)
    omega
  intro E _ U A excluded big few small
  obtain ⟨J,sub,off,full,ind⟩ := rank_extend U A Aᶜ
  rw [Set.union_compl_self] at full
  have jr : rk U J = J.ncard := by
    have := Capacity.card U J
    have := Capacity.subadd U A J
    omega
  let D := (A ∪ J)ᶜ
  have count : nullity U Set.univ ≤ D.ncard + 2 := by
    have c := Set.ncard_add_ncard_compl (A ∪ J)
    rw [Set.ncard_union_eq off] at c
    unfold nullity at few ⊢
    rw [Set.ncard_univ]
    unfold D
    omega
  have rank : rk (center U J) D ≤ overlap U A Aᶜ := by
    have ds : D ⊆ Aᶜ := fun _ hi ha ↦ hi (Or.inl ha)
    have := Linking.mono (center U J) ds
    have eq := Outside.pin_rank U J Aᶜ
    rw [Set.union_eq_self_of_subset_right sub] at eq
    rw [overlap,Set.union_compl_self]
    omega
  have bound := (linear (center U J) (paddedExclusion n U J excluded).1 D).trans
    (Nat.mul_le_mul_left α rank)
  obtain ⟨S,inside,many,low⟩ := Sparse.group _ _ _ (Sparse.enough big small bound count)
  have dis : Disjoint (A ∪ J) S := Set.disjoint_left.mpr (fun _ h hs ↦ inside hs h)
  obtain ⟨asub,jsub⟩ := Set.disjoint_union_left.mp dis
  refine ⟨J ∪ S,Set.disjoint_union_right.mpr ⟨off,asub⟩,?_⟩
  have pin := Outside.pin_rank U J S
  rw [Set.union_comm] at pin
  have lo := Linking.mono U (show A ∪ J ⊆ A ∪ J ∪ S from Set.subset_union_left)
  rw [nullity,Set.ncard_union_eq jsub,overlap,← Set.union_assoc]
  omega

end GroupOptimization.GeneralDeltaIP.Grid
