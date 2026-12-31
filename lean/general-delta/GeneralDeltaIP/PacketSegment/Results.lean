import GeneralDeltaChallenges.PacketSegment

namespace GroupOptimization.GeneralDeltaIP.Packet

open Function

private theorem spaced_inj {P : Type} [LinearOrder P] {k : ℕ} {x y : Fin k → P}
    (sep : spaced x y) : Injective x ∧ Injective y := by
  have diff (i j) (ne : i ≠ j) : x i ≠ x j ∧ y i ≠ y j := by
    rcases sep i j ne with lt | gt
    · exact ⟨((le_max_left _ _).trans_lt (lt.trans_le (min_le_left _ _))).ne,
        ((le_max_right _ _).trans_lt (lt.trans_le (min_le_right _ _))).ne⟩
    · exact ⟨((le_max_left _ _).trans_lt (gt.trans_le (min_le_left _ _))).ne',
        ((le_max_right _ _).trans_lt (gt.trans_le (min_le_right _ _))).ne'⟩
  exact ⟨fun i j eq ↦ by_contra fun ne ↦ (diff i j ne).1 eq,
    fun i j eq ↦ by_contra fun ne ↦ (diff i j ne).2 eq⟩

theorem ends : Ends := by
  intro R C S T K n k m A L p x b fam i
  constructor
  · cases i using Fin.cases with
    | zero => exact fam.first
    | succ j => exact (spaced_inj (fam.spans j)).2
  · cases i using Fin.lastCases with
    | last => exact fam.last
    | cast j => exact (spaced_inj (fam.spans j)).1

private theorem consecutive {m r : ℕ} {i : Fin (r+2) → Fin (m+2)}
    {j : Fin (r+1) → Fin (m+1)} (seg : Segment i j) (l : Fin r) :
    ∃ u : Fin m, j l.castSucc = u.castSucc ∧ j l.succ = u.succ := by
  have eq := (seg.right l.castSucc).symm.trans (seg.left l.succ)
  have step : (j l.castSucc).val + 1 = (j l.succ).val := congrArg Fin.val eq
  exact ⟨⟨(j l.castSucc).val, by omega⟩, rfl, Fin.ext step.symm⟩

theorem restrict : Restrict := by
  intro R C S T K n k m r A L p x b fam i j seg e cross
  refine ⟨?_, ?_, ?_, ?_, cross, ?_⟩
  · intro l u
    simp only [comp_apply, seg.left, seg.right]
    exact fam.visit (j l) u
  · exact fun u v ne s t ↦ fam.separate u v ne (j s) (j t)
  · have fst : i 0 = (j 0).castSucc := seg.left 0
    change Injective (fun u ↦ L.gap (p (i 0)) (x u (j 0)))
    rw [fst]
    exact (ends L p x b fam (j 0)).1
  · have lst : i (Fin.last (r+1)) = (j (Fin.last r)).succ := seg.right (Fin.last r)
    change Injective (fun u ↦ L.gap (p (i (Fin.last (r+1)))) (x u (j (Fin.last r))))
    rw [lst]
    exact (ends L p x b fam (j (Fin.last r))).2
  · intro l
    obtain ⟨u, left, right⟩ := consecutive seg l
    simp only [comp_apply, seg.left, left, right]
    exact fam.spans u

end GroupOptimization.GeneralDeltaIP.Packet
