import GeneralDeltaChallenges.RepairExchange
import GeneralDeltaIP.RepairBasics.Results

/-! # Maximum section rank and comparison of releases -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Module
open scoped Classical

theorem maximumExists : MaximumExists := by
  intro I _ U O m
  let ranks := (Finset.range (finrank (ZMod 2) U + 1)).filter (rankAt U O m)
  have mem (s) : s ∈ ranks ↔ rankAt U O m s := by
    refine ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨?_, h⟩⟩
    obtain ⟨L, sub, _, _, rfl⟩ := h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_mono (section_le sub)))
  have ne : ranks.Nonempty := by
    refine ⟨_, (mem _).mpr ⟨⊥, ⟨Set.univ, (cut_all U).symm⟩, three_bot O, ?_, rfl⟩⟩
    exact fun _ hx nz ↦ (nz hx).elim
  obtain ⟨s, hs, best⟩ := ranks.exists_max_image id ne
  exact ⟨s, (mem s).mp hs, fun r hr ↦ best r ((mem r).mpr hr)⟩

theorem increase : Increase := by
  intro I _ U V O n a le bound limit L sectionL three
  have inter : Section U (U ⊓ L) := by
    obtain ⟨S, rfl⟩ := sectionL
    refine ⟨S, ?_⟩
    ext x
    rw [Submodule.mem_inf, mem_cut, mem_cut]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, le h.1, h.2⟩⟩
  have low := limit _ inter (three.restrict inf_le_right)
  have high := Submodule.finrank_mono (sup_le le (section_le sectionL))
  have rank := Submodule.finrank_sup_add_finrank_inf_eq U L
  omega

theorem compareReleases_of_votes (v : Votes) : CompareReleases := by
  intro I _ U O K u H D few W Y B valid charts d hd x rx ex f hf z rz ez same e he
  obtain ⟨i, j, ij, xi, xj⟩ := v U O K u H D few B valid charts d hd x rx ex e he
  obtain ⟨k, l, kl, zk, zl⟩ := v U O K u H D few B valid charts f hf z rz ez e he
  have compare (s : Fin 3) (xs : agrees Y (insert e (B s)) x)
      (zs : agrees Y (insert e (B s)) z) : x e = z e := by
    obtain ⟨a, ha, xa⟩ := xs
    obtain ⟨b, hb, zb⟩ := zs
    have eq : a = b := (valid.2 s).2.agree ha hb fun t ht ↦
      (xa t (.inr ht)).symm.trans ((same t (Set.mem_iUnion.mpr ⟨s, ht⟩)).trans (zb t (.inr ht)))
    rw [xa e (Set.mem_insert _ _), zb e (Set.mem_insert _ _), eq]
  have overlap : i = k ∨ i = l ∨ j = k ∨ j = l := by omega
  rcases overlap with rfl | rfl | rfl | rfl
  · exact compare _ xi zk
  · exact compare _ xi zl
  · exact compare _ xj zk
  exact compare _ xj zl

end GroupOptimization.GeneralDeltaIP.PairRepair
