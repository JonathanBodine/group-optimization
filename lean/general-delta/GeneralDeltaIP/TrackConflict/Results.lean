import GeneralDeltaChallenges.TrackConflict
import GeneralDeltaIP.PiercingTwo.Results

/-! # Cutting both orders at points that pierce every conflicting box -/

namespace GroupOptimization.GeneralDeltaIP.Track

open scoped Classical

theorem findPair : FindPair := by
  intro I P Q _ _ x y D bad b
  cases b
  · have miss : ¬apart x y D := fun h ↦ bad (.inr h)
    unfold apart at miss
    push Not at miss
    exact miss
  have miss : ¬together x y D := fun h ↦ bad (.inl h)
  unfold together at miss
  push Not at miss
  exact miss

private theorem no_hit {P : Type} [LinearOrder P] {A : Set P} {u v : P}
    (same : sameSide A u v) (lt : u < v) : ¬ (A ∩ Set.Icc u v).Nonempty := by
  rintro ⟨p, hp, left, right⟩
  obtain ⟨lo, hi⟩ := same p hp
  exact lt.not_ge ((lo.mp left).trans (hi.mpr right))

theorem fromBudget : FromBudget := by
  intro I P Q _ _ _ _ _ x y k budget
  have endpoints (t : conflict x y) : t.val.1.1 ≤ t.val.1.2 ∧ t.val.2.1 ≤ t.val.2.2 := by
    obtain ⟨i, hi, _⟩ := findPair x y _ t.property false
    exact ⟨hi.1.1.trans hi.1.2, hi.2.1.trans hi.2.2⟩
  obtain ⟨A, B, size, hit⟩ := Piercing.twoOrders
    (fun t : conflict x y ↦ t.val.1.1) (fun t ↦ t.val.1.2)
    (fun t ↦ t.val.2.1) (fun t ↦ t.val.2.2) k
    (fun t ↦ (endpoints t).1) (fun t ↦ (endpoints t).2) budget
  refine ⟨A, B, size, ?_⟩
  intro D same
  by_contra bad
  obtain ⟨i, hi, j, hj, lt, up⟩ := findPair x y D bad false
  change y i < y j at up
  have live : D.Nonempty := ⟨i, hi⟩
  obtain ⟨a, ha, xmin⟩ := Set.exists_min_image D x D.toFinite live
  obtain ⟨b, hb, xmax⟩ := Set.exists_max_image D x D.toFinite live
  obtain ⟨c, hc, ymin⟩ := Set.exists_min_image D y D.toFinite live
  obtain ⟨d, hd, ymax⟩ := Set.exists_max_image D y D.toFinite live
  let t := ((x a, x b), y c, y d)
  have sub : D ⊆ box x y t := fun l hl ↦
    ⟨⟨xmin l hl, xmax l hl⟩, ymin l hl, ymax l hl⟩
  have conflictBox : ¬aligned x y (box x y t) := by
    rintro (pos | neg)
    · exact bad (.inl fun u hu v hv ↦ pos u (sub hu) v (sub hv))
    exact bad (.inr fun u hu v hv ↦ neg u (sub hu) v (sub hv))
  rcases hit ⟨t, conflictBox⟩ with left | right
  · exact no_hit (same a ha b hb).1 ((xmin i hi).trans_lt (lt.trans_le (xmax j hj))) left
  exact no_hit (same c hc d hd).2 ((ymin i hi).trans_lt (up.trans_le (ymax j hj))) right

end GroupOptimization.GeneralDeltaIP.Track
