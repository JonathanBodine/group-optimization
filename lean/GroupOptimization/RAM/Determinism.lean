import Challenges.Model
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Ring.Rat

/-! # Determinism for programs without oracle access -/

namespace GroupOptimization.GroupSFM.Machine

variable {p : Code} {x y z : Value}

/-- The oracle and the program determine the answer and all four cost fields. -/
theorem Exec.deterministic {a b : Cost} (h : Exec silent p x a y) (h' : Exec silent p x b z) : a = b ∧ y = z := by
  induction h generalizing b z with
  | prim h =>
    cases h' with
    | prim k => cases Option.some.inj (h.symm.trans k); exact ⟨rfl, rfl⟩
  | ask h _ => exact False.elim h
  | pair _ _ ih jh =>
    cases h' with
    | pair k l =>
      obtain ⟨rfl, rfl⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | comp _ _ ih jh =>
    cases h' with
    | comp k l =>
      obtain ⟨rfl, rfl⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | branchT _ _ ih jh =>
    cases h' with
    | branchT k l =>
      obtain ⟨rfl, _⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
    | branchF k _ => cases (ih k).2
  | branchF _ _ ih jh =>
    cases h' with
    | branchT k _ => cases (ih k).2
    | branchF k l =>
      obtain ⟨rfl, _⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | tab _ _ ih jh =>
    cases h' with
    | tab k l =>
      obtain ⟨rfl, hn⟩ := ih k
      cases hn
      cases funext fun i ↦ (jh i (l i)).1
      cases funext fun i ↦ (jh i (l i)).2
      exact ⟨rfl, rfl⟩
  | @loop p q r x a b n c y _ _ _ ih jh kh =>
    cases h' with
    | @loop _ _ _ _ _ _ m d w k l t =>
      obtain ⟨rfl, hn⟩ := ih k
      cases hn
      obtain ⟨rfl, h0⟩ := jh l
      have he : ∀ i ≤ n, y i = w i := by
        intro i hi
        induction i with
        | zero => exact h0
        | succ i si =>
          have hstep := t ⟨i, hi⟩
          simp only [← si (by omega)] at hstep
          exact (kh ⟨i, hi⟩ hstep).2
      have hc : c = d := by
        funext i
        have hstep := t i
        rw [← he i i.isLt.le] at hstep
        exact (kh i hstep).1
      rw [hc, he n le_rfl]
      exact ⟨rfl, rfl⟩

theorem IExec.deterministic {p : ICode} {a b : Cost} {x y z : Value}
    (h : IExec p x a y) (h' : IExec p x b z) : a = b ∧ y = z := by
  induction h generalizing b z with
  | rational he =>
    cases h' with
    | rational he' => exact he.deterministic he'
  | divide _ hx hy =>
    cases h' with
    | divide _ hx' hy' =>
      have eq := hx.symm.trans hx'
      simp only [Value.integerPair, Value.pair.injEq, Value.rat.injEq, Int.cast_inj] at eq
      obtain ⟨rfl, rfl⟩ := eq
      cases hy.trans hy'.symm
      exact ⟨rfl, rfl⟩
  | pair _ _ ih jh =>
    cases h' with
    | pair k l =>
      obtain ⟨rfl, rfl⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | comp _ _ ih jh =>
    cases h' with
    | comp k l =>
      obtain ⟨rfl, rfl⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | branchT _ _ ih jh =>
    cases h' with
    | branchT k l =>
      obtain ⟨rfl, _⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
    | branchF k _ => cases (ih k).2
  | branchF _ _ ih jh =>
    cases h' with
    | branchT k _ => cases (ih k).2
    | branchF k l =>
      obtain ⟨rfl, _⟩ := ih k
      obtain ⟨rfl, rfl⟩ := jh l
      exact ⟨rfl, rfl⟩
  | tab _ _ ih jh =>
    cases h' with
    | tab k l =>
      obtain ⟨rfl, hn⟩ := ih k
      cases hn
      cases funext fun i ↦ (jh i (l i)).1
      cases funext fun i ↦ (jh i (l i)).2
      exact ⟨rfl, rfl⟩
  | @loop p q r x a b n c y _ _ _ ih jh kh =>
    cases h' with
    | @loop _ _ _ _ _ _ m d w k l t =>
      obtain ⟨rfl, hn⟩ := ih k
      cases hn
      obtain ⟨rfl, h0⟩ := jh l
      have he : ∀ i ≤ n, y i = w i := by
        intro i hi
        induction i with
        | zero => exact h0
        | succ i si =>
          have hstep := t ⟨i, hi⟩
          simp only [← si (by omega)] at hstep
          exact (kh ⟨i, hi⟩ hstep).2
      have hc : c = d := by
        funext i
        have hstep := t i
        rw [← he i i.isLt.le] at hstep
        exact (kh i hstep).1
      rw [hc, he n le_rfl]
      exact ⟨rfl, rfl⟩

end GroupOptimization.GroupSFM.Machine
