import GeneralDeltaChallenges.RailOrder
import GeneralDeltaIP.RailsOrder.Results

/-! # Ordering the convex hulls of role classes -/

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Records Rails SquareTest

variable {R S : Type} {n m l : ℕ} {v : Fin m → R → Rim n} {w : Fin l → S → Rim n}

private theorem hull_before {s t : Set (Rim n)} (h : precedes s t) :
    precedes (hull s) (hull t) := by
  rintro x ⟨_, _, b, hb, _, xb⟩ y ⟨a, ha, _, _, ay, _⟩
  exact lt_of_le_of_lt xb ((h b hb a ha).trans_le ay)

private def prior (v : Fin m → R → Rim n) (w : Fin l → S → Rim n) (a : R) (b : S) :=
  ∀ i j, v i a < w j b

private theorem order_roles {a : R} {b : S} (i : Fin m) (j : Fin l)
    (test : ∀ c d, together v c a → together w d b → prior v w c d ∨ prior w v d c)
    (ab : prior v w a b) : precedes (track v a) (track w b) := by
  apply hull_before
  rintro _ ⟨u, c, ca, rfl⟩ _ ⟨z, d, db, rfl⟩
  have bb : together w b b := by
    have no : ¬ earlier w b b := fun h ↦ (h j j).false
    exact ⟨no, no⟩
  have cb := (test c b ca bb).resolve_right fun bc ↦
    ca.2 fun k t ↦ (ab k j).trans (bc j t)
  exact ((test c d ca db).resolve_right fun dc ↦
    db.1 fun k t ↦ (dc k i).trans (cb i t)) u z

private theorem separate_tracks {a : R} {b : S} (i : Fin m) (j : Fin l)
    (test : ∀ c d, together v c a → together w d b → prior v w c d ∨ prior w v d c) :
    separate (track v a) (track w b) := by
  have aa : ¬ earlier v a a := fun h ↦ (h i i).false
  have bb : ¬ earlier w b b := fun h ↦ (h j j).false
  rcases test a b ⟨aa, aa⟩ ⟨bb, bb⟩ with ab | ba
  · exact Or.inl (order_roles i j test ab)
  · exact Or.inr (order_roles j i (fun d c db ca ↦ (test c d ca db).symm) ba)

theorem trackOrder : TrackOrder := by
  intro R n m v hm ord a b diff
  let i : Fin m := ⟨0, by omega⟩
  apply separate_tracks i i
  intro c d ca db
  by_contra bad
  have cd : together v c d := ⟨fun h ↦ bad (.inl h), fun h ↦ bad (.inr h)⟩
  have equiv := (cohorts v hm ord).1
  exact diff (equiv.trans (equiv.symm ca) (equiv.trans cd db))

theorem between : Between := by
  intro R S n m l v w hm hl _ _ ind a b
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin l := ⟨0, by omega⟩
  apply separate_tracks i j
  intro c d _ _
  by_cases h : v i c < w j d
  · exact Or.inl fun u z ↦ (ind i j u z c d).2.mp h
  · right
    intro z u
    obtain ⟨ne, iff⟩ := ind u z i j c d
    exact lt_of_le_of_ne (le_of_not_gt (mt iff.mp h)) ne.symm

end GroupOptimization.GeneralDeltaIP.RailOrder
