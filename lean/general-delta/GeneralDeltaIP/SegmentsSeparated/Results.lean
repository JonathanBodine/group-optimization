import GeneralDeltaChallenges.SegmentsSelect

namespace GroupOptimization.GeneralDeltaIP.Segments

open Border Timed Signal Track

theorem uniqueLink : UniqueLink := by
  intro n S T P hp i j ne parityEq
  have incident : ∃ e : Fin n, i = e.castSucc ∨ i = e.succ := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨⟨i.val, by omega⟩, .inl rfl⟩
    · exact ⟨⟨i.val-1, by omega⟩, .inr (Fin.ext (by simp only [Fin.val_succ]; omega))⟩
  obtain ⟨e, here⟩ := incident
  have away : ¬(j = e.castSucc ∨ j = e.succ) := by
    rintro (rfl | rfl) <;> rcases here with rfl | rfl <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at parityEq <;> omega
  exact ⟨e, (hp i e).trans (ite_eq_left here), (hp j e).trans (ite_eq_right away)⟩

theorem between : Between := by
  intro R C S T K A d L a b c j ab ac low high eq
  have check := L.read (L.place a) b j ab.symm
  by_cases h : A.entry a j = L.base (L.place a) j
  · have right := (L.read _ c j ac.symm).mp (eq.symm.trans h)
    exact h.trans (check.mpr (high.trans_lt right)).symm
  have other : A.entry b j ≠ L.base (L.place a) j :=
    fun hb ↦ h ((L.read _ a j rfl).mpr (low.trans_lt (check.mp hb)))
  exact (show ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y by decide) _ _ _ h other

theorem separatedOf (early : EarlyLate) : Separated := by
  intro n r d S T K P L u v hp uv same
  obtain ⟨_, start, stop⟩ := early P u v uv
  let pos (i : Fin (n+1)) (b : Bool) := L.pos (side u v (i,b))
  have place (i : Fin (n+1)) (b : Bool) : L.place (side u v (i,b)) = L.place (i,u) := by
    cases b
    · rfl
    · exact (same i).symm
  have exclude (i j : Fin (n+1)) (ne : i ≠ j) (par : parity i = parity j)
      (track : L.place (i,u) = L.place (j,u)) (a b c : Bool)
      (lo : pos i a ≤ pos j b) (hi : pos j b ≤ pos i c) : False := by
    obtain ⟨e, one, zero⟩ := uniqueLink P hp i j ne (congrArg Fin.val par)
    have test (q) := between L (side u v (i,a)) (side u v (j,b)) (side u v (i,c)) q
      ((place i a).trans (track.trans (place j b).symm))
      ((place i a).trans (place i c).symm) lo hi
    have atStart := test (e, 0)
    have atStop := test (e, Fin.last r)
    simp only [start, side, one, zero, add_zero, true_implies] at atStart
    simp only [stop, side, true_implies] at atStop
    rw [atStop] at atStart
    exact one_ne_zero (add_left_cancel (atStart.trans (add_zero _).symm))
  have ordered (i j : Fin (n+1)) (ne : i ≠ j) (par : parity i = parity j)
      (track : L.place (i,u) = L.place (j,u)) (le : pos i false ≤ pos j false) :
      ∀ b c, pos i b < pos j c := by
    intro b c
    have lt : pos i false < pos j c := lt_of_not_ge fun rev ↦
      exclude j i ne.symm par.symm track.symm c false false rev le
    exact lt_of_not_ge fun rev ↦ exclude i j ne par track false c b lt.le rev
  intro i j ne par track
  exact (le_total (pos i false) (pos j false)).imp (ordered i j ne par track)
    (ordered j i ne.symm par.symm track.symm)

end GroupOptimization.GeneralDeltaIP.Segments
