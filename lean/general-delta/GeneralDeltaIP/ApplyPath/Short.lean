import GeneralDeltaChallenges.DisplayIP
import GeneralDeltaIP.SignedReduction.Results
import GeneralDeltaIP.Program.Basic

/-! # A dimension bound for the incidence display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix Module Cap
open scoped Classical

open Stable.Box (act)

variable {m n : ℕ}

private theorem width_one (v : Fin m → ℤ) (h : Simple v) (j : Fin m) :
    (GroupSFM.Machine.Value.rat (v j)).width ≤ 3 := by
  rcases h with rfl|⟨u,rfl⟩|⟨u,w,ne,rfl⟩
  · simp only [Pi.zero_apply]
    decide
  · simp only [unit,act]
    split_ifs <;> decide
  by_cases hu : j = u.1
  · simp only [Pi.add_apply,unit,act,hu,ite_eq_right ne,add_zero]
    split_ifs <;> decide
  simp only [Pi.add_apply,unit,act,ite_eq_right hu,zero_add]
  split_ifs <;> decide

theorem raw_bound {A : Matrix (Fin n) (Fin m) ℤ} (h : ∀ i, Simple (A i)) (le : m ≤ n) :
    cost (raw A) ≤ (n+2)^3 := by
  have bound : (raw A).width ≤ 3 :=
    max_le (Nat.zero_le _) (Finset.sup_le fun i _ ↦
      GroupSFM.Machine.Value.rats_width fun j ↦ width_one _ (h i) j)
  refine (Nat.add_le_add_left bound _).trans ?_
  simp only [raw, GroupSFM.Machine.Value.integerMatrix, GroupSFM.Machine.Value.words,
    GroupSFM.Machine.Value.integerVector,GroupSFM.Machine.Value.rats_words,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have := Nat.mul_le_mul_left n le
  nlinarith [Nat.zero_le (n^3)]

theorem short : Short := by
  refine ⟨3,?_⟩
  rintro D k n X z ⟨Y,⟨_,m,A,rfl,_,simple,root⟩,_⟩
  have h := (A.map (Int.castRingHom ℚ)).rank_le_card_height
  rw [readingRank (inverse A simple root).1 ℚ, Fintype.card_fin] at h
  exact raw_bound simple h

end GroupOptimization.GeneralDeltaIP.Gain.Reading
