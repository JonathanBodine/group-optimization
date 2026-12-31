import GeneralDeltaChallenges.PairDualBound
import GeneralDeltaIP.SignalEnds.Results

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Relations Signal Timed Function

theorem difference : Difference := by
  rintro n S T P hp ⟨i, b⟩ j
  unfold complementary
  rw [add_add_add_comm, (integrateStep _).2]
  cases b
  · have ne := (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne
    by_cases eq : i = j.castSucc
    · subst i
      simp [row, switchSide, reading, hp j.castSucc j, ne]
    · simp [row, switchSide, reading, hp i j, eq]
  · simp [row, switchSide, reading]

private def encode {n : ℕ} (v : Bits (Fin (n+1))) : Bits (Fin n) × ZMod 2 :=
  (fun j ↦ v j.castSucc + v j.succ, v 0)

private theorem encode_inj {n : ℕ} : Injective (encode (n := n)) := by
  intro v w eq
  funext i
  induction i using Fin.induction with
  | zero => exact congrArg Prod.snd eq
  | succ j ih =>
    have step : v j.castSucc + v j.succ = w j.castSucc + w j.succ :=
      congrFun (congrArg Prod.fst eq) j
    rw [ih] at step
    exact add_left_cancel step

theorem rows : Rows := by
  intro n S T P M hp
  let X := Set.range (fun i ↦ complementary P i + complementary P ((opposite M).mate i))
  have into : Set.MapsTo encode X (differences P M ×ˢ (Set.univ : Set (ZMod 2))) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨switchSide i, ?_⟩, Set.mem_univ _⟩
    funext j
    have rev : switchSide ((opposite M).mate i) = M.mate (switchSide i) := by
      simp [opposite, switchSide]
    simp only [encode, Pi.add_apply]
    rw [add_add_add_comm (complementary P i j.castSucc), difference P hp,
      difference P hp, rev]
  simpa only [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] using
    Set.ncard_le_ncard_of_injOn encode into encode_inj.injOn

end GroupOptimization.GeneralDeltaIP.PairDual
