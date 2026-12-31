import GeneralDeltaChallenges.PacketBracket

namespace GroupOptimization.GeneralDeltaIP.Packet

open Border Track Function

variable {I K R C S T : Type} {A : Chart R C S T} {n t : ℕ}

private theorem bracket_true (L : Plan A K n) (a : K) (x y : Fin t → C)
    (h : tight L) (br : brackets L a x y true) :
    ∃ p : Fin t → R, (∀ u, L.place (p u) = a) ∧
      flips A p x true ∧ flips A p y false := by
  obtain ⟨meet, f, dir, sep, inside⟩ := br
  have cmp (i j : Fin t) (lt : i < j) : f (L.gap a (y i)) < f (L.gap a (x j)) :=
    lt_of_le_of_lt (le_max_right _ _) ((sep i j lt).trans_le (min_le_left _ _))
  have order (i : Fin t) : f (L.gap a (x i)) < f (L.gap a (y i)) := inside i
  have different (i j : R) (c : C) (hi : L.place i = a) (hj : L.place j = a)
      (lo : L.pos i < L.gap a c) (up : L.gap a c ≤ L.pos j) :
      A.entry i c ≠ A.entry j c := by
    intro eq
    exact up.not_gt ((L.read a j c hj).mp (eq.symm.trans ((L.read a i c hi).mpr lo)))
  rcases dir with mono | anti
  · choose p hp pos using fun i ↦ h a (y i) (meet i).2
    have diag (i) : L.gap a (x i) < L.gap a (y i) := mono.lt_iff_lt.mp (order i)
    have off (i j) (lt : i < j) : L.gap a (y i) < L.gap a (x j) :=
      mono.lt_iff_lt.mp (cmp i j lt)
    refine ⟨p, hp, ?_, ?_⟩
    · intro i j lt
      have lower := off i j lt
      have upper := diag j
      have pi := pos i
      have pj := pos j
      exact different _ _ _ (hp i) (hp j) (by omega) (by omega)
    · intro i j lt
      have lower := off j i lt
      have upper := diag i
      have pi := pos i
      have pj := pos j
      exact (different _ _ _ (hp j) (hp i) (by omega) (by omega)).symm
  · choose p hp pos using fun i ↦ h a (x i) (meet i).1
    have diag (i) : L.gap a (y i) < L.gap a (x i) := anti.lt_iff_gt.mp (order i)
    have off (i j) (lt : i < j) : L.gap a (x j) < L.gap a (y i) :=
      anti.lt_iff_gt.mp (cmp i j lt)
    refine ⟨p, hp, ?_, ?_⟩
    · intro i j lt
      have lower := off i j lt
      have upper := diag i
      have pi := pos i
      have pj := pos j
      exact (different _ _ _ (hp j) (hp i) (by omega) (by omega)).symm
    · intro i j lt
      have lower := off j i lt
      have upper := diag j
      have pi := pos i
      have pj := pos j
      exact different _ _ _ (hp i) (hp j) (by omega) (by omega)

private theorem flips_inj {p : Fin t → R} {x : Fin t → C} (h : flips A p x true) :
    Injective p := by
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact (h i j lt (congrArg (fun r ↦ A.entry r (x j)) eq)).elim
  · exact same
  · exact (h j i gt (congrArg (fun r ↦ A.entry r (x i)) eq.symm)).elim

theorem bracket : Bracket := by
  intro R C S T K n t A L a x y b h br
  cases b
  · obtain ⟨meet, f, dir, sep, inside⟩ := br
    have rev : brackets L a y x true := by
      refine ⟨fun i ↦ (meet i).symm, f, dir, ?_, inside⟩
      intro i j lt
      rw [max_comm, min_comm]
      exact sep i j lt
    obtain ⟨p, hp, hy, hx⟩ := bracket_true L a y x h rev
    exact ⟨p, flips_inj hy, hp, hx, hy⟩
  · obtain ⟨p, hp, hx, hy⟩ := bracket_true L a x y h br
    exact ⟨p, flips_inj hx, hp, hx, hy⟩

theorem turnSamples : TurnSamples := by
  intro R C S T K I n t A L a q f b h inj br
  choose p distinct place left right using fun i ↦ bracket L (a i) _ _ b h (br i)
  refine ⟨fun u i ↦ p i u, ⟨?_, distinct⟩, fun i ↦ ⟨left i, ?_⟩⟩
  · intro u i j eq
    exact inj ((place i u).symm.trans ((congrArg L.place eq).trans (place j u)))
  · simpa only [Equiv.symm_apply_apply] using right (f i)

end GroupOptimization.GeneralDeltaIP.Packet
