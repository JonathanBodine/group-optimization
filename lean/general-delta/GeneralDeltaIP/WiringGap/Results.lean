import GeneralDeltaChallenges.WiringGap

/-! # Finding consecutive bulk labels with no intervening pin -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

open Signal

private def pinsThrough {n : ℕ} (D : Anchors.Panel n) (t : Bool) (i : Fin (n+1)) :=
  {e ∈ D.pins | e.2 = t ∧ e.1 ≤ i}

private theorem gapOfEqual {n : ℕ} (D : Anchors.Panel n) (t : Bool) (i j : Fin (n+1))
    (hi : (i,t) ∈ D.bulk) (hj : (j,t) ∈ D.bulk) (lt : i < j)
    (eq : (pinsThrough D t i).ncard = (pinsThrough D t j).ncard) :
    ∃ a, gap D t a j := by
  have clear (l : Fin (n+1)) (low : i < l) (high : l ≤ j) : (l,t) ∉ D.pins := by
    intro pin
    have strict : pinsThrough D t i ⊂ pinsThrough D t j := by
      refine ⟨fun _ e ↦ ⟨e.1, e.2.1, e.2.2.trans lt.le⟩, ?_⟩
      intro sub
      exact low.not_ge (sub (show (l,t) ∈ pinsThrough D t j from ⟨pin, rfl, high⟩)).2.2
    exact (Set.ncard_lt_ncard strict (Set.toFinite _)).ne eq
  let S := {a : Fin (n+1) | a < j ∧ (a,t) ∈ D.bulk}
  obtain ⟨a, ha, best⟩ := Set.exists_max_image S id S.toFinite ⟨i, lt, hi⟩
  have le : i ≤ a := best i ⟨lt, hi⟩
  refine ⟨a, ha.1, ha.2, hj, clear j lt le_rfl, ?_⟩
  intro l al lj hl
  rcases hl with bulk | pin
  · exact al.not_ge (best l ⟨lj, bulk⟩)
  · exact clear l (le.trans_lt al) lj.le pin

theorem findGap : Gap := by
  intro n D many
  let color : Label n → Bool × Fin (D.pins.ncard+1) := fun e ↦
    (e.2, ⟨(pinsThrough D e.2 e.1).ncard,
      Nat.lt_succ_of_le (Set.ncard_le_ncard (fun _ h ↦ h.1))⟩)
  by_contra none
  have inj : Set.InjOn color D.bulk := by
    rintro ⟨i,t⟩ hi ⟨j,u⟩ hj eq
    have side : t = u := congrArg Prod.fst eq
    subst u
    have card : (pinsThrough D t i).ncard = (pinsThrough D t j).ncard :=
      congrArg (fun c ↦ c.2.val) eq
    rcases lt_trichotomy i j with lt | same | gt
    · obtain ⟨a, gap⟩ := gapOfEqual D t i j hi hj lt card
      exact (none ⟨t, a, j, gap⟩).elim
    · rw [same]
    · obtain ⟨a, gap⟩ := gapOfEqual D t j i hj hi gt card.symm
      exact (none ⟨t, a, i, gap⟩).elim
  apply many.not_ge
  have bound := Set.ncard_le_ncard_of_injOn color (fun _ _ ↦ Set.mem_univ _) inj
  simpa using bound

end GroupOptimization.GeneralDeltaIP.Wiring
