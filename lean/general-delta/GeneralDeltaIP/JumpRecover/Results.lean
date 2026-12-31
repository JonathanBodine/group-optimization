import GeneralDeltaChallenges.JumpRecover

/-! # Reading jumps on disjoint windows of three copies -/

namespace GroupOptimization.GeneralDeltaIP.Jump

open Track Packet Border

theorem thirds : Thirds := by
  intro k r large
  refine ⟨⟨fun i ↦ ⟨3*i.val,by omega⟩,fun i ↦ ⟨3*i.val+1,by omega⟩,
    fun i ↦ ⟨3*i.val+2,by omega⟩,?_,?_,?_⟩⟩
  · exact fun i ↦ Nat.lt_succ_self _
  · exact fun i ↦ Nat.lt_succ_self _
  intro i j ij
  simp only [Fin.lt_def]
  omega

private theorem opposite : ∀ x y b : ZMod 2, x ≠ y →
    (x = b ∧ y ≠ b) ∨ (y = b ∧ x ≠ b) := by decide

theorem recover : Recover := by
  intro R C S T K I J n k A L B z x p rep places i j diff u v w uv vw
  have up : A.entry (z u i) (x v j) = B.upper i j := by
    have h := congrArg (fun M ↦ M.entry (u,i) (v,j)) rep
    simpa [tile,pick,uv] using h
  have down : A.entry (z w i) (x v j) = B.lower i j := by
    have h := congrArg (fun M ↦ M.entry (w,i) (v,j)) rep
    simpa [tile,pick,vw,vw.not_gt] using h
  have ne : A.entry (z u i) (x v j) ≠ A.entry (z w i) (x v j) := by
    rw [up,down]
    exact diff
  have split := opposite _ _ (L.base (p i) (x v j)) ne
  simp only [ne_eq, L.read _ _ _ (places u i), L.read _ _ _ (places w i), not_lt] at split
  rcases split with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · exact ⟨⟨⟨_,places u i,lo⟩,⟨_,places w i,hi⟩⟩,
      (min_le_left _ _).trans_lt lo,hi.trans (le_max_right _ _)⟩
  exact ⟨⟨⟨_,places w i,lo⟩,⟨_,places u i,hi⟩⟩,
    (min_le_right _ _).trans_lt lo,hi.trans (le_max_left _ _)⟩

variable {P : Type} [LinearOrder P]

private theorem zone_cmp {a b c d x y : P} (hx : x ∈ zone a b) (hy : y ∈ zone c d)
    (ac : a < c) (ad : a < d) (bc : b < c) (bd : b < d) : x < y :=
  hx.2.trans_lt ((max_lt (lt_min ac ad) (lt_min bc bd)).trans hy.1)

theorem separated : Separated := by
  intro P _ k r f W x y dir hx hy
  have cmp (i j : Fin r) (ij : i < j) :
      max (x i) (y i) < min (x j) (y j) ∨ max (x j) (y j) < min (x i) (y i) := by
    have sep := W.sep i j ij
    have hi := (W.low i).trans (W.high i)
    have hj := (W.low j).trans (W.high j)
    rcases dir with inc | dec
    · left
      calc
        _ ≤ max (f (W.prev i)) (f (W.post i)) := max_le (hx i).2 (hy i).2
        _ < min (f (W.prev j)) (f (W.post j)) := by
          rw [max_eq_right (inc hi).le, min_eq_left (inc hj).le]
          exact inc sep
        _ ≤ _ := le_min (hx j).1.le (hy j).1.le
    right
    calc
      _ ≤ max (f (W.prev j)) (f (W.post j)) := max_le (hx j).2 (hy j).2
      _ < min (f (W.prev i)) (f (W.post i)) := by
        rw [max_eq_left (dec hj).le, min_eq_right (dec hi).le]
        exact dec sep
      _ ≤ _ := le_min (hx i).1.le (hy i).1.le
  have space : spaced x y := by
    intro i j ne
    exact (lt_or_gt_of_ne ne).elim (cmp i j) (fun h ↦ (cmp j i h).symm)
  refine ⟨?_,space⟩
  intro i j same
  by_contra ne
  rcases space i j ne with h | h
  · exact ((le_max_left _ _).trans_lt (h.trans_le (min_le_left _ _))).ne same
  exact ((le_max_left _ _).trans_lt (h.trans_le (min_le_left _ _))).ne same.symm

theorem stillCross : StillCross := by
  intro P _ k r f g W x y b cross hx hy i j
  cases b
  · exact zone_cmp (hy j) (hx i) (cross _ _) (cross _ _) (cross _ _) (cross _ _)
  exact zone_cmp (hx i) (hy j) (cross _ _) (cross _ _) (cross _ _) (cross _ _)

end GroupOptimization.GeneralDeltaIP.Jump
