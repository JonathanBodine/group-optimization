import GeneralDeltaChallenges.OrientedCoordinates

/-! # Oriented endpoints and the half-integral cut rule -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Roles

private theorem flipLt {h k : ℕ} (F : Frame h k) (d : Bool) (i j : ℤ) (x y : Bool) :
    pos F (!d) i x < pos F (!d) j y ↔ pos F d j y < pos F d i x := by
  cases d <;> simp [pos, sign]

theorem interval : Interval := by
  intro h k F d i j
  have distinct : pos F d i false ≠ pos F d i true := by
    have ne := F.layout.distinct (site F i)
    cases d <;> simp only [pos, sign, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have flip (i j : ℤ) : left F d i j ↔ left F (!d) j i :=
    ⟨fun h a b ↦ (flipLt F d j i a b).mpr (h b a),
      fun h a b ↦ (flipLt F d j i b a).mp (h b a)⟩
  refine ⟨?_, ?_, ?_, flip i j⟩
  · rcases lt_or_gt_of_ne distinct with lt | gt
    · simpa [entry, lt.not_gt] using lt
    · simp [entry, gt]
  · rcases lt_or_gt_of_ne distinct with lt | gt
    · simp [entry, flipLt, lt, lt.not_gt]
    · simp [entry, flipLt, gt, gt.not_gt]
  · intro eq ne
    have cmp := F.layout.disjoint (site F i) (site F j) ne eq
    have increasing (i j : ℤ)
        (h : ∀ x y, F.layout.pos (site F i, x) < F.layout.pos (site F j, y)) :
        left F false i j := by
      intro x y
      simp [pos, sign, h x y]
    cases d with
    | false => exact cmp.imp (increasing i j) (increasing j i)
    | true =>
      exact cmp.symm.imp (fun h ↦ (flip i j).mpr (increasing j i h))
        (fun h ↦ (flip j i).mpr (increasing i j h))

theorem cutLaw : CutLaw := by
  intro h k F d i c x
  have read : val F i x c = F.layout.base (track F i) (link F c) ↔
      F.layout.pos (site F i,x) < F.layout.gap (track F i) (link F c) :=
    F.layout.read (site F i,x) (link F c)
  have flip : ∀ a b : ZMod 2, a = b + 1 ↔ ¬a = b := by decide
  cases d <;> simp only [early, pos, cut, sign, Bool.false_eq_true, ite_false, ite_true,
    add_zero, ne_eq, flip, read] <;> omega

end GroupOptimization.GeneralDeltaIP.Oriented
