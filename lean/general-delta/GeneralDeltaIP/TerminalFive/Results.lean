import GeneralDeltaIP.TerminalFive.Choose

/-! # Spanning sets among the five selected points -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open scoped Classical

theorem splitFive : SplitFive := by
  intro K _ _ _ B w d dim _ _ _ _ _ P R ps rs pn rn cover
  let U := (P : Set K) ∪ (R : Set K)
  have sub : (B : Set K) ⊆ insert w (insert d U) := by
    intro x hx
    by_cases hw : x = w
    · exact .inl hw
    by_cases hd : x = d
    · exact .inr (.inl hd)
    refine .inr (.inr ?_)
    by_cases zero : x = 0
    · exact .inl (zero.symm ▸ P.zero_mem)
    exact cover ⟨hx,zero,hw,hd⟩
  have low : 8 ≤ (insert w (insert d U)).ncard := by
    have le := Set.ncard_le_ncard sub
    rw [Five.card,dim] at le
    exact le
  have upper := Set.ncard_insert_le d U
  have upper' := Set.ncard_insert_le w (insert d U)
  have six : 6 ≤ U.ncard := by omega
  have pd := Five.smaller dim ps pn
  have rd := Five.smaller dim rs rn
  have pc : (P : Set K).ncard ≤ 2^2 := by
    rw [Five.card]; exact Nat.pow_le_pow_right (by decide) pd
  have rc : (R : Set K).ncard ≤ 2^2 := by
    rw [Five.card]; exact Nat.pow_le_pow_right (by decide) rd
  have diff : P ≠ R := by
    intro eq
    have same : U = (R : Set K) := by simp [U,eq]
    rw [same] at six
    omega
  have inter := (Set.ncard_pos ((P : Set K) ∩ (R : Set K)).toFinite).mpr
    ⟨0, P.zero_mem, R.zero_mem⟩
  have count := Set.ncard_union_add_ncard_inter (P : Set K) (R : Set K)
  change U.ncard + _ = _ at count
  have planeP : rk P = 2 := by
    by_contra ne
    have le : (P : Set K).ncard ≤ 2^1 := by
      rw [Five.card]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have planeR : rk R = 2 := by
    by_contra ne
    have le : (R : Set K).ncard ≤ 2^1 := by
      rw [Five.card]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have card : U.ncard = 6 := Five.union_planes dim ps rs planeP planeR diff
  have awayW : w ∉ U := by
    intro hit
    rw [Set.insert_eq_of_mem (show w ∈ insert d U from .inr hit)] at low
    omega
  have awayD : d ∉ U := by
    intro hit
    rw [Set.insert_eq_of_mem hit] at upper' low
    omega
  exact ⟨planeP,planeR,fun h ↦ awayW (.inl h),fun h ↦ awayW (.inr h),
    fun h ↦ awayD (.inl h),fun h ↦ awayD (.inr h)⟩

theorem fourOfFive : FourOfFive := by
  intro K _ _ _ B w d dim _ _ hd _ _
  let P := lin {x ∈ five B w d | x + d ∈ five B w d}
  have le : P ≤ B := Submodule.span_le.mpr fun _ hx ↦ hx.1.1
  have sub : (B : Set K) ⊆ insert w (insert d (insert (w+d) (P : Set K))) := by
    intro x hx
    by_cases hw : x = w
    · exact .inl hw
    by_cases hxd : x = d
    · exact .inr (.inl hxd)
    by_cases hsum : x = w+d
    · exact .inr (.inr (.inl hsum))
    refine .inr (.inr (.inr ?_))
    by_cases zero : x = 0
    · exact zero.symm ▸ P.zero_mem
    apply Submodule.subset_span
    refine ⟨⟨hx,zero,hw,hxd⟩,B.add_mem hx hd,?_,?_,?_⟩
    · exact fun h ↦ hxd ((eq_neg_of_add_eq_zero_left h).trans (minus_eq _))
    · exact fun h ↦ hsum (by rw [← h,add_assoc,twice,add_zero])
    exact fun h ↦ zero (add_right_cancel (h.trans (zero_add _).symm))
  change P = B
  by_contra ne
  have lo := Set.ncard_le_ncard sub
  rw [Five.card,dim] at lo
  have bound : (P : Set K).ncard ≤ 2^2 := by
    rw [Five.card]
    exact Nat.pow_le_pow_right (by decide) (Five.smaller dim le ne)
  have a := Set.ncard_insert_le (w+d) (P : Set K)
  have b := Set.ncard_insert_le d (insert (w+d) (P : Set K))
  have c := Set.ncard_insert_le w (insert d (insert (w+d) (P : Set K)))
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
