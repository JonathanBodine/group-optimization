import GeneralDeltaChallenges.TrackNetRecord

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Track

theorem constantSide : ConstantSide := by
  intro R C S T K n A L X H cover a i j
  induction j using Fin.induction with
  | zero =>
    intro le out _
    rwa [← le_antisymm le (Fin.zero_le i)]
  | succ j ih =>
    intro le out clear
    rcases le.eq_or_lt with eq | lt
    · rwa [← eq]
    have prev : i ≤ j.castSucc := Nat.le_of_lt_succ lt
    have step : j.castSucc ≤ j.succ := Fin.castSucc_lt_succ.le
    have left := ih prev out (fun v lo hi ↦ clear v lo (hi.trans step))
    intro right
    have edge : net L Set.univ (point a j.succ) (point a j.castSucc) :=
      ⟨Set.mem_univ _, rfl, Or.inr rfl⟩
    exact (cover _ right _ left edge).elim (clear _ le le_rfl) (clear _ prev step)

private theorem binary : ∀ x y u : ZMod 2, x ≠ u → y ≠ u → x = y := by decide

theorem readPatterns : ReadPatterns := by
  intro R C S T K I n A L X H z cover record r s eq hr hs c hc
  have ordered (x y : R) (same : z x = z y) (le : L.pos x ≤ L.pos y)
      (out : point (L.place x) (L.pos x) ∉ X) : A.entry x c = A.entry y c := by
    obtain ⟨place, compare, hit⟩ := record x y same
    by_cases mem : Sum.inr c ∈ H
    · exact hit c mem
    have left := L.read (L.place x) x c rfl
    have right := L.read (L.place x) y c place.symm
    by_cases low : L.pos x < L.gap (L.place x) c
    · by_cases high : L.pos y < L.gap (L.place x) c
      · exact (left.mpr low).trans (right.mpr high).symm
      have up := le_of_not_gt high
      have clear (v) (lo : L.pos x ≤ v) (hi : v ≤ L.gap (L.place x) c) :
          point (L.place x) v ∉ H := by
        intro h
        have cmp := compare v h
        exact low.not_ge (up.trans ((cmp.2.mp lo).trans (cmp.1.mpr (hi.trans up))))
      have gap := constantSide L X H cover _ _ _ low.le out clear
      have meet : contacts L (L.place x) c := ⟨⟨x, rfl, low⟩, y, place.symm, up⟩
      have edge : net L Set.univ (Sum.inr c) (point (L.place x) (L.gap (L.place x) c)) :=
        ⟨Set.mem_univ _, meet, rfl⟩
      exact ((cover _ hc _ gap edge).elim mem (clear _ low.le le_rfl)).elim
    · exact binary _ _ _ (mt left.mp low) (fun h ↦ low (le.trans_lt (right.mp h)))
  rcases le_total (L.pos r) (L.pos s) with le | le
  · exact ordered r s eq le hr
  · exact (ordered s r eq.symm le hs).symm

end GroupOptimization.GeneralDeltaIP.TrackNet
