import GeneralDeltaChallenges.RailStrands
import GeneralDeltaIP.RailOrderTracks.Results

/-! # Combining two independent strands in opposite directions -/

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Records Rails SquareTest RailGrid

private theorem apart {n : ℕ} {A B C D : Set (Rim n)} (sep : separate A B)
    (ac : C ⊆ A) (bd : D ⊆ B) : Disjoint C D := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases sep with h | h
  · exact (h x (ac hx) x (bd hy)).false
  · exact (h x (bd hy) x (ac hx)).false

private theorem in_track {n p : ℕ} {f : Rung p → Rim n} {A : Set (Rim n)}
    (h : ∀ i j l, passage f i j l ⊆ A) (u : Rung p) : f u ∈ A := by
  exact h u.1 u.2 u.2 (by simp [passage, region])

theorem matchStrands : Match := by
  intro R S I J n p v w dir f r g j hp vo wo ind left right
  have sep := between v w (by omega) (by omega) vo wo ind
  obtain ⟨a,ha⟩ := left.through
  obtain ⟨b,hb⟩ := right.through
  have far (i : I) (k : J) : Disjoint (pinRange g i) (pinRange j k) := by
    obtain ⟨u,hu⟩ := left.pinTrack i
    obtain ⟨t,ht⟩ := right.pinTrack k
    exact apart (sep u t) hu ht
  constructor
  · constructor
    · rintro ⟨i,(_|_),k⟩
      · exact left.margin (i,k)
      · exact right.margin (i,k)
    · rintro i (_|_) x y
      · exact left.sideEq i x y
      · exact right.sideEq i x y
    · rintro (_|_) i k h
      · exact left.order i k h
      · exact right.order i k h
    · rcases sep a b with h | h
      · exact Or.inl fun i k ↦ h _ (in_track ha i) _ (in_track hb k)
      · exact Or.inr fun i k ↦ h _ (in_track hb i) _ (in_track ha k)
  · constructor
    · rintro (i|k)
      · exact left.safePin i
      · exact right.safePin k
    · rintro (i|k)
      · exact left.pinSide i
      · exact right.pinSide k
    · rintro (i|k) (u|t) ne
      · exact left.distinct i u (fun eq ↦ ne (congrArg Sum.inl eq))
      · exact far i t
      · exact (far u k).symm
      · exact right.distinct k t (fun eq ↦ ne (congrArg Sum.inr eq))
    · rintro (i|k) ⟨m,(_|_),x⟩
      · exact left.avoid i m x.castSucc x.succ
      · obtain ⟨u,hu⟩ := left.pinTrack i
        exact apart (sep u b) hu (hb m x.castSucc x.succ)
      · obtain ⟨t,ht⟩ := right.pinTrack k
        exact (apart (sep a t) (ha m x.castSucc x.succ) ht).symm
      · exact right.avoid k m x.castSucc x.succ

end GroupOptimization.GeneralDeltaIP.RailOrder
