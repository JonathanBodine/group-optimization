import GeneralDeltaChallenges.PartnersRule

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset
open scoped Classical

private theorem extendPairs {I : Type} (f : I → I) (D : Finset I) (even : Even D.card) :
    ∃ g : I → I, ∀ i ∈ D, g i ∈ D ∧ g (g i) = i ∧ g i ≠ i ∧
      (f i ∈ D → f i ≠ i → f (f i) = i → g i = f i) := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl | live
    · exact ⟨id, by simp⟩
    have pos := card_pos.mpr live
    obtain ⟨m, size⟩ := even
    have pair : ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧
        ((f a = b ∧ f b = a) ∨ ¬∃ i ∈ D, f i ∈ D ∧ f i ≠ i ∧ f (f i) = i) := by
      by_cases found : ∃ i ∈ D, f i ∈ D ∧ f i ≠ i ∧ f (f i) = i
      · obtain ⟨a, ha, hb, ne, fix⟩ := found
        exact ⟨a, ha, f a, hb, ne.symm, .inl ⟨rfl, fix⟩⟩
      obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (show 1 < D.card by omega)
      exact ⟨a, ha, b, hb, ne, .inr found⟩
    obtain ⟨a, ha, b, hb, ne, chosen⟩ := pair
    let E := (D.erase a).erase b
    have num : E.card = D.card - 2 := by
      unfold E
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, hb⟩),
        card_erase_of_mem ha]
      omega
    have sub : E ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have strict : E ⊂ D := ⟨sub, fun sup ↦ by have := card_le_card sup; omega⟩
    obtain ⟨g, good⟩ := ih E strict ⟨m-1, by omega⟩
    let h (i : I) := if i = a then b else if i = b then a else g i
    have left : h a = b := ite_eq_left rfl
    have right : h b = a := by simp [h, ne.symm]
    have rest (i) (hi : i ∈ E) : h i = g i := by
      obtain ⟨ib, tmp⟩ := mem_erase.mp hi
      simp [h, ib, (mem_erase.mp tmp).1]
    refine ⟨h, ?_⟩
    intro i hi
    by_cases ia : i = a
    · subst i
      rw [left, right]
      refine ⟨hb, rfl, ne.symm, fun mem diff twice ↦ ?_⟩
      exact (chosen.resolve_right (fun no ↦ no ⟨a, ha, mem, diff, twice⟩)).1.symm
    by_cases ib : i = b
    · subst i
      rw [right, left]
      refine ⟨ha, rfl, ne, fun mem diff twice ↦ ?_⟩
      exact (chosen.resolve_right (fun no ↦ no ⟨b, hb, mem, diff, twice⟩)).2.symm
    have inside : i ∈ E := mem_erase.mpr ⟨ib, mem_erase.mpr ⟨ia, hi⟩⟩
    obtain ⟨keep, twice, diff, agree⟩ := good i inside
    rw [rest i inside, rest _ keep]
    refine ⟨sub keep, twice, diff, ?_⟩
    intro mem distinct back
    obtain ⟨fa, fb⟩ := chosen.resolve_right (fun no ↦ no ⟨i, hi, mem, distinct, back⟩)
    have xa : f i ≠ a := fun eq ↦ ib (back.symm.trans ((congrArg f eq).trans fa))
    have xb : f i ≠ b := fun eq ↦ ia (back.symm.trans ((congrArg f eq).trans fb))
    exact agree (mem_erase.mpr ⟨xb, mem_erase.mpr ⟨xa, mem⟩⟩) distinct back

theorem completion : Completion := by
  intro I _ f even
  obtain ⟨g, good⟩ := extendPairs f univ (by rwa [card_univ])
  exact ⟨g, fun i ↦ (good i (mem_univ _)).2.1, fun i ↦ (good i (mem_univ _)).2.2.1,
    fun i ↦ (good i (mem_univ _)).2.2.2 (mem_univ _)⟩

end GroupOptimization.GeneralDeltaIP.Partners
