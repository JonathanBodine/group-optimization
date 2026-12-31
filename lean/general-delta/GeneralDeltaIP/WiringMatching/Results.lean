import GeneralDeltaChallenges.WiringChecks

/-! # Matching two lists of sites and imposing local equalities -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

theorem matching : Matching := by
  intro n k U room route I _ p q size ip iq
  have bound : (Set.range q).ncard < n := by
    rw [Set.ncard_range_of_injective iq, Nat.card_eq_fintype_card]
    exact size.trans_lt room
  apply U.pull (route size p q ip iq) (U.direct _ bound)
  intro a b c moved
  constructor
  · intro ok i
    exact (moved i).symm.trans (ok _ ⟨i,rfl⟩)
  · rintro ok _ ⟨i,rfl⟩
    exact (moved i).trans (ok i)

theorem localChecksOf (one : LocalCheck) : LocalChecks := by
  intro n k U room route S q size reads ok D
  induction D, D.toFinite using Set.Finite.induction_on with
  | empty =>
    intro _
    simpa using ok
  | @insert t D _ _ ih =>
    intro sub
    have ht := sub (Set.mem_insert t D)
    have rest : D ⊆ S ×ˢ S := Set.Subset.trans (Set.subset_insert _ _) sub
    have localReads : readsOnly S (fun a b ↦ (∀ u ∈ D, a u.1 = a u.2) ∧ q a b) := by
      intro a b c eq
      apply and_congr _ (reads a b c eq)
      apply forall_congr'
      intro u
      apply forall_congr'
      intro hu
      rw [eq _ (rest hu).1, eq _ (rest hu).2]
    simpa only [Set.forall_mem_insert, and_assoc] using
      one U room route S _ size localReads (ih rest) t.1 ht.1 t.2 ht.2

end GroupOptimization.GeneralDeltaIP.Wiring
