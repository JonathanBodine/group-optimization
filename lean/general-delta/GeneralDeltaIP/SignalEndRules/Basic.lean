import GeneralDeltaChallenges.SignalEnds

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Relations Border Timed

private theorem integrate_add {n : ℕ} (v w : Bits (Fin n)) :
    integrate (v + w) = integrate v + integrate w := by
  funext i
  simp only [integrate, Pi.add_apply, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

private theorem offset_add {n : ℕ} {S T : Type} [Fintype T] (P : Road n S T)
    (x y : Bits (Fin (n+1))) (z u : Bits T) :
    offset P (x+y) (z+u) = offset P x z + offset P y u := by
  unfold offset
  rw [← integrate_add]
  congr 1
  funext i
  simp only [evaluate, Pi.add_apply, add_mul, sum_add_distrib, add_dotProduct]
  ac_rfl

theorem endRules_of_incidence (total : Integrate) (image : Incidence) : EndRules := by
  intro n S T _ P
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z u
    funext i
    simp only [ends, offset_add, Pi.add_apply]
    split
    · ac_rfl
    · simp
  · intro x z i
    have cancel : ∀ a b : ZMod 2, a + (a + b) = b := by decide
    simp [ends, cancel]
  · intro x z
    simp [ends, offset, (total _).1]
  · intro x z i b pathP
    have step : offset P x z i.castSucc + offset P x z i.succ =
        evaluate P.base x i + (z ⬝ᵥ P.feed i) :=
      (total (fun j ↦ evaluate P.base x j + (z ⬝ᵥ P.feed j))).2 i
    cases b
    · simpa [ends, reading] using step
    · have sum : evaluate (fun s j ↦ reading P s j true) x i =
          evaluate P.base x i + evaluate P.jump x i := by
        simp [evaluate, reading, mul_add, sum_add_distrib]
      simp only [ends, ite_true, sum, image P pathP x i]
      rw [add_add_add_comm, step]
      ac_rfl

end GroupOptimization.GeneralDeltaIP.Signal
