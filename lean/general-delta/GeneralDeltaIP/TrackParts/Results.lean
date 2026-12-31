import GeneralDeltaChallenges.TrackRefinement

/-! # Active gaps on the refined pieces of a track -/

namespace GroupOptimization.GeneralDeltaIP.Track

open Border

variable {R C S T K J : Type} {A : Chart R C S T} {n : ℕ} {L : Plan A K n}
    {M : Plan A J n} {g : J → K} {H : K → Set (Fin (n+1))}

/-- Since a contact has rows on both sides of its gap, the gap lies
strictly on the side of a cut occupied by the rows of its piece. -/
private theorem side (h : Refines L M g H) {a : J} {r : R} (hr : M.place r = a)
    {t : Fin (n+1)} (ht : t ∈ H (g a)) :
    (L.pos r < t → ∀ i, contacts M a i → M.gap a i < t) ∧
    (¬ L.pos r < t → ∀ i, contacts M a i → t < M.gap a i) := by
  have old (i : R) (hi : M.place i = a) : L.place i = g a :=
    (h.part i).symm.trans (congrArg g hi)
  have agree (i : R) (hi : M.place i = a) : L.pos r < t ↔ M.pos i < t := by
    rw [h.row]
    exact (h.same r i ((old r hr).trans (old i hi).symm)).mp (hr.trans hi.symm)
      t (by rw [old r hr]; exact ht)
  constructor
  · rintro left i ⟨_,j,hj,le⟩
    exact lt_of_le_of_lt le ((agree j hj).mp left)
  rintro right i ⟨⟨j,hj,lt⟩,_⟩
  exact lt_of_le_of_lt (le_of_not_gt (mt (agree j hj).mpr right)) lt

theorem oneSide : OneSide := by
  intro R C S T K J A n L M g H h a i j hi hj t ht
  obtain ⟨r,hr,_⟩ := hi.1
  obtain ⟨left,right⟩ := side h hr ht
  by_cases lt : L.pos r < t
  · have u := left lt i hi
    have v := left lt j hj
    exact ⟨iff_of_true u.le v.le,iff_of_false u.not_ge v.not_ge⟩
  have u := right lt i hi
  have v := right lt j hj
  exact ⟨iff_of_false u.not_ge v.not_ge,iff_of_true u.le v.le⟩

theorem distinctPieces : DistinctPieces := by
  rintro R C S T K J A n L M g H h a b ne eq ⟨i,hi⟩ ⟨j,hj⟩
  have old : L.place i = g a := (h.part i).symm.trans (congrArg g hi)
  have same : L.place i = L.place j := by rw [old,eq,← h.part j,hj]
  have diff : ¬ ∀ t ∈ H (g a), L.pos i < t ↔ L.pos j < t := by
    intro agree
    have e := (h.same i j same).mpr (by rw [old]; exact agree)
    exact ne (hi.symm.trans (e.trans hj))
  push Not at diff
  obtain ⟨t,ht,opposite⟩ := diff
  refine ⟨t,ht,?_⟩
  have x := side h hi ht
  have y := side h hj (show t ∈ H (g b) from eq ▸ ht)
  rcases opposite with ⟨lt,le⟩ | ⟨le,lt⟩
  · exact .inl ⟨x.1 lt,y.2 le.not_gt⟩
  exact .inr ⟨x.2 le.not_gt,y.1 lt⟩

end GroupOptimization.GeneralDeltaIP.Track
