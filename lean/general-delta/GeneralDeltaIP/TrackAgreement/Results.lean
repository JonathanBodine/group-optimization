import GeneralDeltaChallenges.TrackAgreement
import GeneralDeltaIP.TrackRetain.Results
import GeneralDeltaIP.TrackRefine.Results
import GeneralDeltaIP.TrackParts.Results
import GeneralDeltaIP.TrackContact.Results
import GeneralDeltaIP.TrackPlan.Results
import GeneralDeltaIP.TrackLists.Results
import GeneralDeltaIP.InterpolationCounts.Results

namespace GroupOptimization.GeneralDeltaIP.Track

theorem agreement : Agreement := by
  intro R C S T K J A n L M g H ref cuts a b
  obtain ⟨X, hx, Y, hy, test⟩ := cuts (g a) (g b)
  let D := {i : shared L (g a) (g b) | i.val ∈ shared M a b}
  have keep := (retain L M g H ref).1
  have sub : shared M a b ⊆ shared L (g a) (g b) :=
    fun i hi ↦ ⟨(keep a i hi.1).1, (keep b i hi.2).1⟩
  have agree := test D (by
    intro i hi j hj
    change i.val ∈ shared M a b at hi
    change j.val ∈ shared M a b at hj
    simp only [Function.comp_apply, ← ref.gap]
    exact ⟨fun t ht ↦ oneSide L M g H ref a _ _ hi.1 hj.1 t (hx ht),
      fun t ht ↦ oneSide L M g H ref b _ _ hi.2 hj.2 t (hy ht)⟩)
  rw [show M.gap a = L.gap (g a) from funext (ref.gap a),
      show M.gap b = L.gap (g b) from funext (ref.gap b)]
  exact agree.imp
    (fun pos i hi j hj ↦ pos ⟨i, sub hi⟩ hi ⟨j, sub hj⟩ hj)
    (fun neg i hi j hj ↦ neg ⟨i, sub hi⟩ hi ⟨j, sub hj⟩ hj)

theorem compatibleRefinement : CompatibleRefinement := by
  intro h
  obtain ⟨r, cut⟩ := contactCuts h
  refine ⟨r + r, ?_⟩
  intro R C S T K _ _ _ _ A n L valid smallS smallT tight
  choose X Y size test using fun a b ↦ cut L a b valid smallS smallT tight
  let H (a : K) := ⋃ b ∈ (Set.univ : Set K), X a b ∪ Y b a
  refine ⟨H, ?_, ?_⟩
  · intro a
    have bound (b : K) (_ : b ∈ (Set.univ : Set K)) : (X a b ∪ Y b a).ncard ≤ r + r :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add
        (le_trans (Nat.le_add_right _ _) (size a b))
        (le_trans (Nat.le_add_left _ _) (size b a)))
    simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Interpolation.unionBound Set.univ (fun b ↦ X a b ∪ Y b a) (r + r) bound
  · intro J M g ref
    apply agreement L M g H ref
    intro a b
    refine ⟨X a b, ?_, Y a b, ?_, test a b⟩
    · exact fun i hi ↦ Set.mem_iUnion₂.mpr ⟨b, Set.mem_univ b, Or.inl hi⟩
    · exact fun i hi ↦ Set.mem_iUnion₂.mpr ⟨a, Set.mem_univ a, Or.inr hi⟩

theorem prepare : Prepare := by
  intro h
  obtain ⟨k, make⟩ := tracks h
  obtain ⟨r, cut⟩ := compatibleRefinement h
  refine ⟨k * 2^(k * r), ?_⟩
  intro R C S T _ _ _ _ smallS smallT A valid
  obtain ⟨c, f, ordered⟩ := make smallS smallT A valid
  obtain ⟨n, L, tight, _, _⟩ := readPositions A c f ordered
  obtain ⟨H, size, ready⟩ := cut L valid smallS smallT tight
  obtain ⟨J, inst, M, g, bound, ref⟩ := refineLists L H _ size
  exact ⟨J, inst, n, M, by simpa using bound, (retain L M g H ref).2.1 tight, ready M g ref⟩

end GroupOptimization.GeneralDeltaIP.Track
