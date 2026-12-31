import GeneralDeltaChallenges.WiringKit

/-! # Packing an ordered list into the first slots and unpacking it -/

namespace GroupOptimization.GeneralDeltaIP.Wiring

variable {n m : ℕ} {U : Kit n}

private theorem chain {p q r : Fin m → Fin n} (first : sends U p q) (last : sends U q r) :
    sends U p r := by
  apply U.weak (U.chain first last)
  rintro a b ⟨c,left,right⟩ i
  exact (right i).trans (left i)

private theorem lower {p : Fin m → Fin n} (mono : StrictMono p)
    (i : Fin m) : i.val ≤ (p i).val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have lt : (p i.castSucc).val < (p i.succ).val := mono Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (ih.trans_lt lt)

private theorem pack (cpy : Copies) (U : Kit n) (bound : m ≤ n)
    (p : Fin m → Fin n) (mono : StrictMono p) :
    sends U p (Fin.castLE bound) ∧ sends U (Fin.castLE bound) p := by
  let slots (t : ℕ) (i : Fin m) := if i.val < t then Fin.castLE bound i else p i
  have both (t : ℕ) (ht : t ≤ m) : sends U p (slots t) ∧ sends U (slots t) p := by
    induction t with
    | zero =>
      have init : sends U p p := U.weak U.same (by rintro a _ rfl i; rfl)
      simpa [slots] using And.intro init init
    | succ t ih =>
      obtain ⟨toOld,fromOld⟩ := ih (by omega)
      let i : Fin m := ⟨t,ht⟩
      let u := Fin.castLE bound i
      have le : u ≤ p i := lower mono i
      obtain ⟨f,forward,down,off⟩ := cpy U u (p i)
      obtain ⟨g,reverse,up,away⟩ := cpy U (p i) u
      rw [min_eq_left le, max_eq_right le] at off
      rw [min_eq_right le, max_eq_left le] at away
      have step (j : Fin m) :
          f (slots (t+1) j) = slots t j ∧ g (slots t j) = slots (t+1) j := by
        unfold slots
        rcases lt_trichotomy j.val t with lt | eq | gt
        · have left : Fin.castLE bound j < u := lt
          rw [ite_eq_left lt,ite_eq_left (Nat.lt_succ_of_lt lt)]
          exact ⟨off _ (.inr (.inl left)),away _ (.inr (.inl left))⟩
        · have ji : j = i := Fin.ext eq
          rw [ite_eq_left (by omega),ite_eq_right (by omega),ji]
          exact ⟨down,up⟩
        · have right : p i < p j := mono gt
          rw [ite_eq_right (by omega),ite_eq_right (by omega)]
          exact ⟨off _ (.inr (.inr right)),away _ (.inr (.inr right))⟩
      refine ⟨chain toOld (U.weak forward ?_), chain (U.weak reverse ?_) fromOld⟩
      · rintro a _ rfl j
        exact congrArg a (step j).1
      · rintro a _ rfl j
        exact congrArg a (step j).2
  have packed : slots m = Fin.castLE bound := funext fun i ↦ ite_eq_left i.isLt
  rw [← packed]
  exact both m le_rfl

theorem relocateOf (cpy : Copies) : Relocate := by
  intro n U m p q hp hq
  have bound : m ≤ n := by simpa using Fintype.card_le_of_injective p hp.injective
  exact chain (pack cpy U bound p hp).1 (pack cpy U bound q hq).2

end GroupOptimization.GeneralDeltaIP.Wiring
