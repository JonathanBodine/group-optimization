import GeneralDeltaChallenges.TrackPlan

namespace GroupOptimization.GeneralDeltaIP.Track

open scoped Classical

theorem cutAt : CutAt := by
  intro R _ D f b u n bound mono
  let H := {i ∈ D | b i = u}
  by_cases live : H.Nonempty
  · obtain ⟨j, ⟨hj, bj⟩, last⟩ := Set.exists_max_image H f H.toFinite live
    refine ⟨⟨f j + 1, Nat.succ_lt_succ (bound j)⟩, ?_, fun _ ↦ ⟨j, hj, rfl⟩⟩
    intro i hi
    exact ⟨fun eq ↦ Nat.lt_succ_of_le (last i ⟨hi, eq⟩),
      fun lt ↦ by_contra fun ne ↦ mono i hi j hj (Nat.le_of_lt_succ lt) ne bj⟩
  · refine ⟨0, ?_, ?_⟩
    · intro i hi
      exact iff_of_false (fun eq ↦ live ⟨i, hi, eq⟩) (Nat.not_lt_zero _)
    · rintro ⟨i, _, lt⟩
      exact (Nat.not_lt_zero _ lt).elim

theorem readPositions : ReadPositions := by
  intro R C S T K _ A c f curves
  let n := Finset.univ.sup f + 1
  have bound (i : R) : f i < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := f) (Finset.mem_univ i))
  choose base mono using fun a j ↦ (curves a).2 j
  choose gap read last using fun a j ↦
    cutAt (cell c a) f (fun i ↦ A.entry i j) (base a j) n bound (mono a j)
  let L : Plan A K n :=
    { place := c
      pos := fun i ↦ ⟨f i, Nat.lt_succ_of_lt (bound i)⟩
      gap := gap
      base := base
      distinct := fun i j eq same ↦
        (curves (c j)).1 (show i ∈ cell c (c j) from eq) (show j ∈ cell c (c j) from rfl)
          (congrArg Fin.val same)
      read := fun a i j hi ↦ read a j i hi }
  refine ⟨n, L, ?_, rfl, fun _ ↦ rfl⟩
  exact fun a j contact ↦ last a j contact.1

end GroupOptimization.GeneralDeltaIP.Track
