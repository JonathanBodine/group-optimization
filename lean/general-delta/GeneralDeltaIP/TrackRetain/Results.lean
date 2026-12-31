import GeneralDeltaChallenges.TrackRefinement

namespace GroupOptimization.GeneralDeltaIP.Track

theorem retain : Retain := by
  intro R C S T K J A n L M g H ref
  have part {i : R} {a : J} (hi : M.place i = a) : L.place i = g a :=
    (ref.part i).symm.trans (congrArg g hi)
  have keep (a : J) (c : C) (h : contacts M a c) :
      contacts L (g a) c ∧ M.gap a c ∉ H (g a) := by
    obtain ⟨⟨i, hi, lo⟩, ⟨j, hj, up⟩⟩ := h
    rw [ref.row] at lo up
    refine ⟨?_, ?_⟩
    · rw [ref.gap] at lo up
      exact ⟨⟨i, part hi, lo⟩, ⟨j, part hj, up⟩⟩
    · intro cut
      have same := (ref.same i j ((part hi).trans (part hj).symm)).mp (hi.trans hj.symm)
      rw [part hi] at same
      exact up.not_gt ((same _ cut).mp lo)
  refine ⟨keep, ?_, ?_⟩
  · intro old a c h
    obtain ⟨u, hu, pred⟩ := old _ _ (keep a c h).1
    refine ⟨u, ?_, by rw [ref.row, ref.gap, pred]⟩
    obtain ⟨⟨i, hi, lo⟩, ⟨j, hj, up⟩⟩ := h
    rw [ref.row, ref.gap] at lo up
    have left : L.pos i ≤ L.pos u := by omega
    have right : L.pos u ≤ L.pos j := by omega
    have same := (ref.same i j ((part hi).trans (part hj).symm)).mp (hi.trans hj.symm)
    refine Eq.trans ?_ hi
    apply (ref.same u i (hu.trans (part hi).symm)).mpr
    intro t ht
    rw [hu, ← part hi] at ht
    exact ⟨fun lt ↦ left.trans_lt lt, fun lt ↦ right.trans_lt ((same t ht).mp lt)⟩
  · intro old a b
    have sub : shared M a b ⊆ shared L (g a) (g b) :=
      fun c hc ↦ ⟨(keep a c hc.1).1, (keep b c hc.2).1⟩
    rw [show M.gap a = L.gap (g a) from funext (ref.gap a),
        show M.gap b = L.gap (g b) from funext (ref.gap b)]
    exact (old (g a) (g b)).imp
      (fun pos i hi j hj ↦ pos i (sub hi) j (sub hj))
      (fun neg i hi j hj ↦ neg i (sub hi) j (sub hj))

end GroupOptimization.GeneralDeltaIP.Track
