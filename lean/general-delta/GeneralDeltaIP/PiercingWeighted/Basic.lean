import GeneralDeltaChallenges.PiercingPrices

/-! # Packing budgets and weighted neighborhoods -/

namespace GroupOptimization.GeneralDeltaIP.Piercing

open Finset
open scoped Classical

variable {I P : Type} {A : I → Set P} {D : Finset I} {i : I} {b : ℕ}

/-- Any packing outside the neighborhood extends by the selected member. -/
private theorem remaining (cap : budget A D (b+1)) (hi : i ∈ D) (live : (A i).Nonempty) :
    budget A (D \ neighborhood A D i) b := by
  intro E sub pack
  have apart (j : I) (hj : j ∈ E) : Disjoint (A i) (A j) := by
    obtain ⟨inside,out⟩ := mem_sdiff.mp (sub hj)
    exact Set.disjoint_left.mpr fun x hx hy ↦ out (mem_filter.mpr ⟨inside,x,hx,hy⟩)
  have fresh : i ∉ E := by
    obtain ⟨x,hx⟩ := live
    exact fun h ↦ Set.disjoint_left.mp (apart i h) hx hx
  have bound : (insert i E).card ≤ b+1 := by
    apply cap _ (insert_subset hi (sub.trans sdiff_subset))
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | ex
    · exact apart y ((mem_insert.mp hy).resolve_left ne.symm)
    rcases mem_insert.mp hy with rfl | ey
    · exact (apart x ex).symm
    exact pack ex ey ne
  rwa [card_insert_of_notMem fresh,Nat.add_le_add_iff_right] at bound

theorem weighted_of_light (light : Light) : Weighted := by
  intro I P _ A L k b live meet small cap w nonneg t pos loads
  suffices bound : ∀ (r : ℕ) (D : Finset I), budget A D r →
      ∑ i ∈ D, w i ≤ 2 * (k : ℚ) * r * t by
    simpa using bound b univ cap
  intro r
  induction r with
  | zero =>
    intro D budgetD
    have empty : D = ∅ := by
      by_contra hn
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
      have bad := budgetD {i} (singleton_subset_iff.mpr hi) (by simp)
      simp at bad
    simp [empty]
  | succ r ih =>
    intro D budgetD
    rcases D.eq_empty_or_nonempty with rfl | existsD
    · rw [sum_empty]
      positivity
    have localLoad (p : P) : load A D w p ≤ t := by
      apply le_trans _ (loads p)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ D)
        (fun j _ _ ↦ ite_nonneg (nonneg j) le_rfl)
    obtain ⟨i,hi,low⟩ := light A L k meet small D w t existsD nonneg pos localLoad
    have rest := ih _ (remaining budgetD hi (live i))
    have sub : neighborhood A D i ⊆ D := filter_subset _ _
    rw [← sum_sdiff (f := w) sub, Nat.cast_succ, mul_add, mul_one, add_mul]
    exact add_le_add rest low

end GroupOptimization.GeneralDeltaIP.Piercing
