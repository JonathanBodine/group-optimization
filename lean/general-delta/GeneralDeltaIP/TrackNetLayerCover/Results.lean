import GeneralDeltaChallenges.TrackNetLayers

namespace GroupOptimization.GeneralDeltaIP.TrackNet

theorem layerCover : LayerCover := by
  intro V _ n b k G G' p A B z f ladder level order ext i j
  obtain ⟨H, size, cover⟩ := order.2 j
  let a : Fin (n+1) := ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  let S := (A i ∩ B i) ∪ (A (i+1) ∩ B (i+1))
  let D := H ∪ (S ∪ {p a})
  refine ⟨D, ?_, ?_⟩
  · have small : S.ncard ≤ 2*b := by
      rw [two_mul]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (ladder.bound i) (ladder.bound (i+1)))
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add size
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add small (by simp))))
  have outside (x) (avoid : x ∉ D) (low : x ∉ A i) (high : x ∈ A (i+1)) :
      x ∉ Set.range p := by
    rintro ⟨r, rfl⟩
    have left : i ≤ r.val := le_of_not_gt fun lt ↦ low ((ladder.cut i).first ⟨r, rfl, lt⟩)
    have right : r.val < i+1 := lt_of_not_ge fun le ↦
      avoid (.inr (.inl (.inr ⟨high, (ladder.cut (i+1)).last ⟨r, rfl, le⟩⟩)))
    have eq : r = a := Fin.ext (by dsimp [a]; omega)
    exact avoid (.inr (.inr (Set.mem_singleton_iff.mpr (congrArg p eq))))
  intro u hu v hv edge
  by_contra! miss
  have upper : u ∈ A (i+1) := (level _ _).mpr
    (hu.elim (fun lt ↦ Nat.lt_succ_of_lt lt) (fun h ↦ Nat.lt_succ_of_le h.1.le))
  have lower : v ∉ A i := fun h ↦ hv (.inl ((level _ _).mp h))
  have lo : u ∉ A i := by
    intro mem
    have notB : u ∉ B i := fun h ↦ miss.1 (.inr (.inl (.inl ⟨mem, h⟩)))
    exact (ladder.cut i).forbid u v notB lower edge
  have hi : v ∈ A (i+1) := by
    have notB : u ∉ B (i+1) := fun h ↦ miss.1 (.inr (.inl (.inr ⟨upper, h⟩)))
    exact by_contra fun h ↦ (ladder.cut (i+1)).forbid u v notB h edge
  have fu : f u < j := (hu.resolve_left (fun lt ↦ lo ((level _ _).mpr lt))).2
  have fv : ¬ f v < j := fun lt ↦ hv (.inr ⟨by
    have := (level _ _).mp hi
    have := mt (level i v).mpr lower
    omega, lt⟩)
  have edge' := ext u v (outside u miss.1 lo upper) (outside v miss.2 lower hi) edge
  exact (cover u fu v fv edge').elim (fun h ↦ miss.1 (.inl h)) (fun h ↦ miss.2 (.inl h))

end GroupOptimization.GeneralDeltaIP.TrackNet
