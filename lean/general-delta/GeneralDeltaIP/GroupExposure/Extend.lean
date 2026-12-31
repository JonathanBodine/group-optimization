import GeneralDeltaChallenges.RelationCut
import GeneralDeltaIP.MarkLink.Results
import GeneralDeltaIP.MarkOrder.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Extending a linking contraction

If a remaining nonterminal is still live after pinning the opposite
shore, pinning it costs one rank there. Submodularity then preserves
the required order bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations.Exposing

open Module Binary Mark Block Wing

variable {ι : Type} [Fintype ι] {T : Space ι} {X Q H : Set ι} {k : ℕ}

theorem increase {S : Set ι} {x : Bits ι} (hx : x ∈ center T S)
    {i : ι} (nz : x i ≠ 0) : rk T S < rk T (insert i S) := by
  let z := restrictCoords (ZMod 2) {i} x
  have hz : z ∈ project (center T S) {i} := mem_project.mpr ⟨x,hx,rfl⟩
  have ne : z ≠ 0 := fun h ↦ nz (congrFun h ⟨i,rfl⟩)
  have : Nontrivial (project (center T S) {i}) :=
    ⟨⟨⟨z,hz⟩,0,fun h ↦ ne (congrArg Subtype.val h)⟩⟩
  have pos : 0 < rk (center T S) {i} := Module.finrank_pos
  rw [← Set.singleton_union,← Outside.pin_rank]
  omega

theorem extend (h : Holds T X Q H k) {i : ι}
    (growth : rk T (Xᶜ ∪ H) < rk T (insert i (Xᶜ ∪ H))) :
    Holds T X Q (insert i H) k := by
  have cost : rk T (insert i H) ≤ rk T H + 1 := Saturation.finrank_project_insert_le T H i
  have drop : rk T (insert i (Q ∪ Xᶜ ∪ H)) + rk T (Q ∪ H) ≤
      rk T (insert i (Q ∪ H)) + rk T (Q ∪ Xᶜ ∪ H) := by
    have sub : Q ∪ H ⊆ Q ∪ Xᶜ ∪ H := Set.union_subset_union_left _ Set.subset_union_left
    have u : insert i (Q ∪ H) ∪ (Q ∪ Xᶜ ∪ H) = insert i (Q ∪ Xᶜ ∪ H) := by
      rw [Set.insert_union,Set.union_eq_self_of_subset_left sub]
    have le := Linking.mono T (Set.subset_inter (Set.subset_insert i _) sub)
    have sm := finrank_project_submodular T (insert i (Q ∪ H)) (Q ∪ Xᶜ ∪ H)
    rw [u] at sm
    exact (Nat.add_le_add_left le _).trans sm
  unfold Holds at h ⊢
  rw [Set.union_insert,Set.union_insert,Set.union_insert]
  omega

theorem maximal (init : ∃ H ⊆ X \ Q, Holds T X Q H k) :
    ∃ H ⊆ X \ Q, k ≤ rk (center T H) Q ∧
      ∀ x ∈ center T (Xᶜ ∪ H), ∀ i ∈ X \ Q, x i = 0 := by
  obtain ⟨H,⟨sub,hold⟩,largest⟩ := Set.exists_max_image
    {H | H ⊆ X \ Q ∧ Holds T X Q H k} Set.ncard (Set.toFinite _) init
  refine ⟨H,sub,?_,?_⟩
  · have mono : rk T (Xᶜ ∪ H) ≤ rk T (Q ∪ Xᶜ ∪ H) :=
      Linking.mono T (Set.union_subset_union_left _ Set.subset_union_right)
    have pin := Outside.pin_rank T H Q
    unfold Holds at hold
    omega
  intro x hx i hi
  by_contra nz
  have next := extend hold (increase hx nz)
  have bound := largest (insert i H) ⟨Set.insert_subset hi sub,next⟩
  have out : i ∉ H := fun mem ↦ nz ((mem_center_iff.mp hx).2 i (.inr mem))
  rw [Set.ncard_insert_of_notMem out] at bound
  omega

end GroupOptimization.GeneralDeltaIP.Relations.Exposing
