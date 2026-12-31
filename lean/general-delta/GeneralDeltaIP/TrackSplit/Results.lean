import GeneralDeltaChallenges.TrackSigns

namespace GroupOptimization.GeneralDeltaIP.Track

open scoped Classical

theorem splitSign : SplitSign := by
  intro I f g z D fst snd ag no
  have opp := ag.resolve_left no
  unfold together at no
  push Not at no
  obtain ⟨i, hi, j, hj, fij, gji⟩ := no
  have same : z i = z j := by
    rcases lt_trichotomy (z i) (z j) with lt | eq | gt
    · exact (gji.not_ge (snd i hi j hj lt)).elim
    · exact eq
    · exact (fij.not_ge (fst j hj i hi gt)).elim
  have low (l) (hl : l ∈ D) (lt : z l < z i) : f l = f i := by
    apply le_antisymm (fst l hl i hi lt)
    exact le_of_not_gt fun less ↦
      gji.not_ge ((opp l hl i hi less).trans (snd l hl j hj (lt.trans_eq same)))
  have high (l) (hl : l ∈ D) (gt : z i < z l) : f l = f j := by
    apply le_antisymm _ (fst j hj l hl (same.symm.trans_lt gt))
    exact le_of_not_gt fun more ↦
      gji.not_ge ((snd i hi l hl gt).trans (opp j hj l hl more))
  refine ⟨z i, ?_⟩
  rintro l hl m hm (left | right)
  · exact (low l hl left.1).trans (low m hm left.2).symm
  · exact (high l hl right.1).trans (high m hm right.2).symm

private theorem flip_left {I : Type} {f g : I → ℤ} {D : Set I}
    (h : aligned f g D) (s : Bool) : aligned (signed s f) g D := by
  cases s
  · exact h
  rcases h with same | opp
  · exact .inr fun i hi j hj lt ↦ same j hj i hi (neg_lt_neg_iff.mp lt)
  · exact .inl fun i hi j hj lt ↦ opp j hj i hi (neg_lt_neg_iff.mp lt)

private theorem flip_right {I : Type} {f g : I → ℤ} {D : Set I}
    (h : aligned f g D) (s : Bool) : aligned f (signed s g) D := by
  cases s
  · exact h
  rcases h with same | opp
  · exact .inr fun i hi j hj lt ↦ neg_le_neg (same i hi j hj lt)
  · exact .inl fun i hi j hj lt ↦ neg_le_neg (opp i hi j hj lt)

private theorem sign_agree {I : Type} (s : Bool) (x : I → ℤ) (i j : I) :
    signed s x i = signed s x j ↔ x i = x j := by
  cases s <;> simp [signed]

theorem threePieces : ThreePieces := by
  intro K I x D cons no
  have start : ∃ a, a ∈ active x D := by
    by_contra none
    apply no
    refine ⟨fun _ ↦ false, fun a b i hi j hj lt ↦ ?_⟩
    exact (none ⟨a, i, hi, j, hj, (show x a i < x a j from lt).ne⟩).elim
  obtain ⟨z, hz⟩ := start
  have pick (a : K) : ∃ s, together (x z) (signed s (x a)) D := by
    rcases cons z a with pos | neg
    · exact ⟨false, pos⟩
    · exact ⟨true, fun i hi j hj lt ↦ neg_le_neg (neg i hi j hj lt)⟩
  choose s hs using pick
  let f a := signed (s a) (x a)
  have bad : ¬ ∀ a b, together (f a) (f b) D := fun h ↦ no ⟨s, h⟩
  obtain ⟨a, notAll⟩ := not_forall.mp bad
  obtain ⟨b, fail⟩ := not_forall.mp notAll
  have live : a ∈ active x D := by
    by_contra silent
    apply fail
    intro i hi j hj lt
    exact (silent ⟨i, hi, j, hj, fun eq ↦ lt.ne ((sign_agree _ _ _ _).mpr eq)⟩).elim
  obtain ⟨c, flat⟩ := splitSign (f a) (f b) (x z) D (hs a) (hs b)
    (flip_right (flip_left (cons a b) (s a)) (s b)) fail
  let p (i : I) : Fin 3 := if x z i < c then 0 else if c < x z i then 2 else 1
  refine ⟨p, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro u ⟨i, hi, j, hj, ne⟩
    exact ⟨i, hi.1, j, hj.1, ne⟩
  · intro rev
    by_cases mid : t = 1
    · obtain ⟨i, ⟨_, pi⟩, j, ⟨_, pj⟩, ne⟩ := rev hz
      unfold p at pi pj
      split_ifs at pi pj <;> omega
    · obtain ⟨i, ⟨hi, pi⟩, j, ⟨hj, pj⟩, ne⟩ := rev live
      apply ne
      apply (sign_agree (s a) (x a) i j).mp
      apply flat i hi j hj
      unfold p at pi pj
      split_ifs at pi pj <;> omega

end GroupOptimization.GeneralDeltaIP.Track
