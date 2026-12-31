import GeneralDeltaChallenges.EnvelopeList

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix BinaryCode
open scoped Classical

theorem encodable : Encodable := by
  intro r n b A B guesses
  unfold guess at guesses
  choose f sparse output using guesses
  let L : Slots b (keys A).card := univ.filter fun p ↦ f p.1 p.2.1 p.2.2 ≠ 0
  refine ⟨L,?_,?_⟩
  · have count : L.card = ∑ i, ∑ j, (nz (f i j)).card := by
      calc
        _ = ∑ p : Fin b × Fin 5 × Fin (keys A).card,
            if f p.1 p.2.1 p.2.2 ≠ 0 then 1 else 0 := by
          rw [sum_boole,Nat.cast_id]
        _ = _ := by
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [Fintype.sum_prod_type]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_boole,Nat.cast_id]
          rfl
    rw [count]
    calc
      _ ≤ ∑ _i : Fin b, ∑ _j : Fin 5, 2 :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sparse i j
      _ = 10 * b := by simp [Nat.mul_comm]
  · have coeff (i j) : coefficients L i j = f i j := by
      funext t
      simp only [coefficients,of_apply,L,mem_filter,mem_univ,true_and]
      exact (by decide : ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x) _
    ext i k
    have rows : (coefficients L i * basis A) = (fun j ↦ f i j ᵥ* basis A) := by
      funext j
      rw [← coeff i j]
      rfl
    change majority (coefficients L i * basis A) k = B i k
    rw [rows,output i]

end GroupOptimization.GeneralDeltaIP.Envelope
