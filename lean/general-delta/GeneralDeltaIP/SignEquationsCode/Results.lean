import GeneralDeltaChallenges.SignCode
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Assembling binary constraint rows from ordered sign tests -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open GroupSFM GroupSFM.Machine
open scoped Classical

private theorem entry_iff {n : ℕ} (S : Finset (Fin n)) (T : labels n)
    (a b : Fin n) (j : Fin (n+1)) :
    (obligation S T a b ∧ (j = a.succ ∨ j = b.succ ∨ j = 0 ∧ ¬ T a b 0)) ↔
      equation S T a b j ≠ 0 := by
  by_cases h : obligation S T a b
  · have ne := h.2.2.1
    cases j using Fin.cases with
    | zero => by_cases t : T a b 0 <;> simp [equation, h, t, eq_comm (a := (0 : Fin (n+1)))]
    | succ k =>
      by_cases ha : k = a
      · subst k
        simp [equation, h, ne]
      simp [equation, h, Pi.single_apply, ha]
  simp [equation, h]

private theorem rowCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {S : ∀ i, Finset (Fin (n i))} {T : ∀ i, labels (n i)} {a b : ∀ i, Fin (n i)}
    (mask : SP E (fun i ↦ .mask (S i))) (data : SP E (fun i ↦ results (T i)))
    (left : SP E (fun i ↦ .idx (a i).val)) (right : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ BinaryCode.vector (equation (S i) (T i) (a i) (b i))) := by
  have pair := (data.get left).get right
  have test := (pair.fst.conj pair.snd).neg
  have active := (mask.mem left).conj ((mask.mem right).conj ((left.eqFin right).neg.conj test))
  refine (mask.len.add (Run.one E)).vec fun D l j ↦ ?_
  have first := j.eqFin (j := fun i : Steps (fun w ↦ n w + 1) ↦ (a i.1).succ)
    ((left.pull l).add (Run.one D))
  have second := j.eqFin (j := fun i : Steps (fun w ↦ n w + 1) ↦ (b i.1).succ)
    ((right.pull l).add (Run.one D))
  have rhs := (j.eqFin (j := fun i : Steps (fun w ↦ n w + 1) ↦ (0 : Fin (n i.1 + 1)))
    (Run.zero D)).conj (pair.fst.neg.pull l)
  exact ((active.pull l).conj (first.disj (second.disj rhs))).iff fun i ↦
    entry_iff (S i.1) (T i.1) (a i.1) (b i.1) i.2

theorem equationsCode : EquationsCode := by
  intro Ω E n S T mask data
  refine (mask.len.mul mask.len).vec fun _ l j ↦ ?_
  have width := mask.len.pull l
  exact rowCode (mask.pull l) (data.pull l) (width.unpackRow width j)
    (width.unpackVertex width j)

end GroupOptimization.GeneralDeltaIP.SignTable
