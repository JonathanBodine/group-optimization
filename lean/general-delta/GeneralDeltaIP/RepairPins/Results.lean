import GeneralDeltaChallenges.RepairExchange
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairUnits.Results

/-! # Minimizing and exchanging pins outside a prescribed shore -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block
open scoped Classical

/-- Split the original pins by shore and minimize the number outside. -/
theorem reducePins : ReducePins := by
  rintro I _ U O K u ⟨_, ⟨A, rfl⟩, three, _, rank⟩
  let F := {D : Set I | ∃ H, fixed U O K u H D}
  have ex : F.Nonempty := by
    refine ⟨A \ K, A ∩ K, Set.inter_subset_right, Set.disjoint_left.mpr
      (fun _ mem hit ↦ mem.2 hit), ?_⟩
    rw [← cut_union, Set.inter_union_sdiff]
    exact ⟨three, rank⟩
  obtain ⟨D, ⟨H, valid⟩, least⟩ := Set.exists_min_image F Set.ncard F.toFinite ex
  exact ⟨H, D, valid, fun H' D' ok ↦ least D' ⟨H', ok⟩⟩

private theorem fewer {I : Type} [Fintype I] {D : Set I} {d : I} (hd : d ∈ D) :
    (D \ {d}).ncard < D.ncard :=
  Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun sub ↦ (sub hd).2 rfl⟩

/-- Each outside pin can be released separately. Otherwise deleting it
would preserve the section and contradict minimality. -/
theorem freePins : FreePins := by
  intro I _ U O K u H D minPins
  obtain ⟨inside, dis, three, rank⟩ := minPins.valid
  apply (onUnits _ _).mpr
  intro d hd
  by_contra missing
  have equal : center (center U H) (D \ {d}) = center (center U H) D := by
    refine le_antisymm ?_ (cut_sub le_rfl Set.sdiff_subset)
    intro x hx
    obtain ⟨base, zero⟩ := mem_cut.mp hx
    refine mem_cut.mpr ⟨base, ?_⟩
    intro i hi
    by_cases eq : i = d
    · subst i
      by_contra nz
      have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ nz
      apply missing
      refine ⟨x, base, fun j hj ↦ ?_⟩
      split
      · rename_i h
        rwa [h]
      rename_i ne
      exact zero j ⟨hj, ne⟩
    exact zero i ⟨hi, eq⟩
  apply (fewer hd).not_ge
  exact minPins.best H _ ⟨inside, dis.mono_left Set.sdiff_subset, by rw [equal]; exact ⟨three, rank⟩⟩

/-- Replacing an outside pin by an inside pin at the same rank must
destroy the three detecting lists. -/
theorem exchangeSection : ExchangeSection := by
  intro I _ U O K u H D minPins d hd e he Z rank three
  apply (fewer hd).not_ge
  refine minPins.best (H ∪ {e}) _
    ⟨Set.union_subset minPins.valid.1 (Set.singleton_subset_iff.mpr he),
      minPins.valid.2.1.mono_left Set.sdiff_subset, ?_⟩
  rw [cut_union, ← cut_union (center U H), Set.union_comm, cut_union]
  exact ⟨three, rank⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
