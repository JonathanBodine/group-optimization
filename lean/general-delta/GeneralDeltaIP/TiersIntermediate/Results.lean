import GeneralDeltaChallenges.TiersStack
import GeneralDeltaIP.CarveAttach.Results

/-! # The intermediate rings survive the final separation -/

namespace GroupOptimization.GeneralDeltaIP.Tiers

open Carve WallGraph

theorem intermediate : Intermediate := by
  intro E V F m l a b H p c d q R A f S stack height split i pos le
  have lt : i < l + 1 := Nat.lt_succ_of_le le
  have ring := height.equal i pos lt.le
  obtain ⟨k,v,g,s,eq,page⟩ := stack.pages i pos lt.le
  have tied : Tied a b H (R i) := by
    rw [← eq]
    exact (attach page.row page.col page.reg).2.2.2
  have keep (e) (he : e ∈ H) (ha : a e ∈ R i) : e ∈ H \ S := by
    refine ⟨he,fun hs ↦ Set.disjoint_left.mp (stack.chain.apart i pos lt.le) ha ?_⟩
    exact stack.chain.before i (l+1) pos lt le_rfl (Or.symm (split.2.2 hs).2.1)
  rw [ring]
  refine ⟨⟨v 0,eq ▸ Set.mem_range_self 0⟩,?_,?_⟩
  · intro x flat
    apply tied x
    rintro u hu w hw ⟨e,he,join⟩
    refine flat u hu w hw ⟨e,keep e he ?_,join⟩
    rcases join with ⟨h,_⟩ | ⟨h,_⟩
    · exact h.symm ▸ hu
    exact h.symm ▸ hw
  intro j ij _ e he
  have val : f (a e) = 2 * i := (show a e ∈ Rings.ring f i by rw [ring]; exact he.2.1)
  exact ⟨keep e he.1 he.2.1,Or.inl (by omega)⟩

end GroupOptimization.GeneralDeltaIP.Tiers
