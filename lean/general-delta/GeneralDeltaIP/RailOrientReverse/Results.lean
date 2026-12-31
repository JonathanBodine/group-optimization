import GeneralDeltaChallenges.RailOrient

/-! # Reversing the order of copies -/

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Records Rails SquareTest
open scoped Classical

variable {R : Type} {n m : ℕ} {v : Fin m → R → Rim n}

private theorem opposite (ord : Orderly v) {i j : Fin m} (lt : i < j) (a b : R) :
    v j b < v i a ↔ ¬ v i a < v j b :=
  ⟨fun h ↦ h.not_gt, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) (ord.apart _ _ lt a b).symm⟩

private theorem flip_order (ord : Orderly v) : Orderly (reverse v true) := by
  refine ⟨fun i j ↦ ord.sideEq i.rev j.rev, fun i j ↦ ord.atOne i.rev j.rev, ?_, ?_⟩
  · intro i j u w ij uw a b
    have h := Fin.rev_lt_rev.mpr ij
    have k := Fin.rev_lt_rev.mpr uw
    exact (opposite ord h b a).trans
      ((not_congr (ord.pair _ _ _ _ h k b a)).trans (opposite ord k b a).symm)
  · intro i j ij a b
    exact (ord.apart _ _ (Fin.rev_lt_rev.mpr ij) b a).symm

private theorem flip_earlier (a b : R) :
    earlier (reverse v true) a b ↔ earlier v a b := by
  constructor
  · intro h i j
    simpa [reverse, transform] using h i.rev j.rev
  · exact fun h i j ↦ h i.rev j.rev

private theorem flip_rises (ord : Orderly v) (hm : 3 ≤ m) (a : R) :
    rises (reverse v true) a a ↔ ¬ rises v a a := by
  constructor
  · intro h k
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have ij : i < j := by simp [i, j, Fin.lt_def]
    exact (opposite ord (Fin.rev_lt_rev.mpr ij) a a).mp (h i j ij)
      (k _ _ (Fin.rev_lt_rev.mpr ij))
  · intro h i j ij
    have lt := Fin.rev_lt_rev.mpr ij
    exact (opposite ord lt a a).mpr fun p ↦ h fun u w uw ↦
      (ord.pair _ _ _ _ lt uw a a).mp p

theorem reversed : Reverse := by
  intro R n m v hm ord rev
  cases rev
  · exact ⟨ord, rfl, fun _ ↦ rfl⟩
  · refine ⟨flip_order ord, ?_, ?_⟩
    · funext a b
      simp only [together, flip_earlier]
    · intro a
      simp [forward, flip_rises ord hm]

end GroupOptimization.GeneralDeltaIP.RailOrder
