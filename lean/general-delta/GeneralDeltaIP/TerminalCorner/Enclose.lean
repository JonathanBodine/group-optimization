import GeneralDeltaChallenges.TerminalEnclose
import GeneralDeltaIP.TerminalCorner.Basic

/-! # Enclosing the four spokes and the columns meeting a blocked set -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Function

theorem enclose : Enclose := by
  intro K _ _ _ M V _ _ S Q H e p t h fan sk a b c cross U Z corner
  let X := outside S H ∪ incident (S ∩ (H : Set K)) h U
  have ends := corner.ends
  rw [fan.supports cross sk] at ends
  refine ⟨X,Set.union_subset Set.sdiff_subset (fun _ hx ↦ hx.1.1),
    Set.subset_union_left,.inl cross.on.2.2.1,corner.small,?_,corner.extra,?_,?_⟩
  · rintro x (hx|⟨mem,hit⟩) ne
    · by_cases eq : x = e
      · rw [eq,fan.pivot.zero,map_zero]
        exact fun _ hv ↦ (hv rfl).elim
      have only : x ∈ outside S H \ {e} := ⟨hx,eq⟩
      rw [cross.triple] at only
      rcases only with rfl|rfl|rfl
      · exact Set.subset_union_left.trans ends
      · exact Set.subset_union_right.trans ends
      exact (ne rfl).elim
    rw [fan.pivot.fixes _ mem.2]
    intro v hv
    by_cases inside : v ∈ U
    · exact .inl inside
    exact .inr (corner.gate_le ⟨⟨x,⟨.inl mem,hit⟩,hv⟩,inside⟩)
  · obtain ⟨v,hv⟩ := corner.some
    obtain ⟨x,mem,hit⟩ := corner.used hv
    rcases mem with mem|rfl|rfl
    · exact ⟨x,.inr ⟨mem,v,hv,hit⟩,v,hv,by rwa [fan.pivot.fixes _ mem.2]⟩
    · exact ⟨a,.inl cross.on.1.1,v,hv,hit⟩
    exact ⟨b,.inl cross.on.2.1.1,v,hv,hit⟩
  intro x hx
  have inside : x ∈ H := by_contra fun out ↦ hx.2 (.inl ⟨hx.1,out⟩)
  exact Set.disjoint_left.mpr fun v hit hv ↦ hx.2 (.inr ⟨⟨hx.1,inside⟩,v,hv,hit⟩)

end GroupOptimization.GeneralDeltaIP.Terminal
