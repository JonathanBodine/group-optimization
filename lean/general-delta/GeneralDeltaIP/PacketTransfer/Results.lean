import GeneralDeltaChallenges.PacketTransfer
import GeneralDeltaIP.PacketTrim.Results

namespace GroupOptimization.GeneralDeltaIP.Packet

open Track

theorem orientLink : OrientLink := by
  intro R C S T K n A L a b f comp dir
  rcases comp a b with same | opp
  · refine ⟨f, dir, ?_⟩
    intro i hi j hj lt
    rcases dir with inc | dec
    · exact inc.monotone (same i hi j hj (inc.lt_iff_lt.mp lt))
    · exact dec.antitone (same j hj i hi (dec.lt_iff_gt.mp lt))
  · refine ⟨fun u ↦ -f u, ?_, ?_⟩
    · rcases dir with inc | dec
      · exact .inr fun _ _ lt ↦ neg_lt_neg (inc lt)
      · exact .inl fun _ _ lt ↦ neg_lt_neg (dec lt)
    · intro i hi j hj lt
      rcases dir with inc | dec
      · exact neg_le_neg (inc.monotone (opp i hi j hj (inc.lt_iff_lt.mp lt)))
      · exact neg_le_neg (dec.antitone (opp j hj i hi (dec.lt_iff_gt.mp lt)))

theorem transfer : Transfer := by
  intro R C S T K n t k A L a b f x y d comp dir order meet sep
  obtain ⟨g, dg, same⟩ := orientLink L a b f comp dir
  refine ⟨g, dg, trim _ _ _ ?_ ?_ ?_⟩
  · exact fun u ↦ scaled g _ _ dg (sep u)
  · exact fun u i j hi hj lt ↦ same _ (meet u i) _ (meet u j) (order.1 u i j hi hj lt)
  · exact fun u v lt i j hi hj ↦ same _ (meet u i) _ (meet v j) (order.2 u v lt i j hi hj)

theorem readBrackets : ReadBrackets := by
  intro R C S T K n t k A L a f x y d dir order meet i j b hi hj lt
  refine ⟨fun u ↦ ⟨(meet u j).2, (meet u i).1⟩, f, dir, ?_, ?_⟩
  · intro u v uv
    have sep := order.2 u v uv
    simp only [max_lt_iff, lt_min_iff] at sep ⊢
    exact ⟨⟨(sep j j hj hj).2.2, (sep i j hi hj).2.1⟩,
      (sep j i hj hi).1.2, (sep i i hi hi).1.1⟩
  · intro u
    have li : live i d := by unfold live at hi ⊢; omega
    have lj : live j d := by unfold live at hj ⊢; omega
    cases b
    · exact (le_max_left _ _).trans_lt ((order.1 u i j li lj lt).trans_le (min_le_right _ _))
    · exact (le_max_right _ _).trans_lt ((order.1 u j i lj li lt).trans_le (min_le_left _ _))

end GroupOptimization.GeneralDeltaIP.Packet
