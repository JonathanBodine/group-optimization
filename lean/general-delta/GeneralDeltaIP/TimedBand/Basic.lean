import GeneralDeltaChallenges.TimedBand

namespace GroupOptimization.GeneralDeltaIP.Timed

open Finset Border

theorem spread : Spread := by
  intro I J _ _ x y
  let b := max (univ.sup fun i ↦ (x i).natAbs) (univ.sup fun j ↦ (y j).natAbs)
  have bx (i) : (x i).natAbs ≤ b :=
    (le_sup (f := fun i ↦ (x i).natAbs) (mem_univ i)).trans (le_max_left _ _)
  have by' (j) : (y j).natAbs ≤ b :=
    (le_sup (f := fun j ↦ (y j).natAbs) (mem_univ j)).trans (le_max_right _ _)
  refine ⟨4*b+2, ?_⟩
  intro t big
  let u (i : I) : Fin t := ⟨2 * (x i + b).toNat + 1, by have := bx i; omega⟩
  let v (j : J) : Fin t := ⟨2 * (y j + b).toNat, by have := by' j; omega⟩
  refine ⟨u, v, ?_⟩
  intro i j
  have hi := bx i
  have hj := by' j
  simp only [Fin.lt_def, u, v]
  omega

theorem readBand_of_pullback (pull : Pullback) : ReadBand := by
  intro R C S T B many I J _ _ p q x y
  obtain ⟨k, chooseTimes⟩ := spread x y
  obtain ⟨t, large, ok⟩ := many k
  obtain ⟨u, v, order⟩ := chooseTimes t large
  have eq : table (fromBand B) p q x y =
      pick (tile B t) (fun i ↦ (u i, p i)) (fun j ↦ (v j, q j)) := by
    apply Chart.mk.injEq _ _ _ _ _ _ |>.mpr
    refine ⟨?_, rfl, rfl⟩
    funext i j
    have bit : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    by_cases lt : x i < y j
    · simp [reading, fromBand, tile, (order i j).1.mpr lt, lt.not_ge]
    · simp [reading, fromBand, tile, (order i j).2.mpr (le_of_not_gt lt),
        mt (order i j).1.mp lt, le_of_not_gt lt, bit]
  rw [eq]
  intro I' J' _ _ p' q'
  exact pull (tile B t) (fun i ↦ (u i, p i)) (fun j ↦ (v j, q j)) ok p' q'

theorem readPath : ReadPath := by
  intro S T d B h i j
  have bit : ∀ a b : ZMod 2, a + b = if a ≠ b then 1 else 0 := by decide
  change B.upper i j + B.lower i j = _
  have test : B.upper i j ≠ B.lower i j ↔ i = j.castSucc ∨ i = j.succ := h i j
  simp only [bit, test]

end GroupOptimization.GeneralDeltaIP.Timed
