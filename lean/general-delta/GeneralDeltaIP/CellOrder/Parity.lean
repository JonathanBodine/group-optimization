import GeneralDeltaIP.Pair.Restrict
import GeneralDeltaIP.Binary.Metric

/-! # A supported even space loses at least one dimension

Omitting one public vertex retains an injective reading: if all other
entries vanish then the total sum recovers the omitted entry.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Pair

open Binary Module

variable {V : Type} [Fintype V] {L : Submodule (ZMod 2) (V → ZMod 2)} {S : Set V}

theorem Supported.finrank_even_le (hs : Supported L S) (he : ∀ x ∈ L, ∑ v, x v = 0) :
    finrank (ZMod 2) L ≤ Nat.card S - 1 := by
  classical
  rcases S.eq_empty_or_nonempty with h | ⟨v,hv⟩
  · have hbot : L = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      change x = 0
      funext i
      exact by_contra fun hi ↦ (show i ∉ S by simp [h]) (hs x hx hi)
    rw [hbot,finrank_bot]
    exact Nat.zero_le _
  let T := S \ {v}
  let f := restrictCoords (ZMod 2) T
  have hker : L ⊓ LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have hx0 := LinearMap.mem_ker.mp hx.2
    have hz (w) (hw : w ≠ v) : x w = 0 := by
      by_contra hn
      exact hn (congrFun hx0 ⟨w,hs x hx.1 hn,hw⟩)
    change x = 0
    funext w
    by_cases hw : w = v
    · subst w
      exact (Fintype.sum_eq_single v hz).symm.trans (he x hx.1)
    exact hz w hw
  have hr := finrank_map_add_finrank_inf_ker L f
  rw [hker,finrank_bot,add_zero] at hr
  rw [← hr,Nat.card_coe_set_eq,← Set.ncard_sdiff_singleton_of_mem hv,← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]
  simpa only [finrank_pi] using (L.map f).finrank_le

end GroupOptimization.GeneralDeltaIP.Pair
