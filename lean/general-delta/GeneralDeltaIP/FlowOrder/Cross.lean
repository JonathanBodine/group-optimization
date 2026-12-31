import GeneralDeltaIP.FlowOrder.Sweep

/-! # Counting changes of membership along a timed trace -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {d : Space n} {A B C : Finset (Fin n)} {k l : ℕ}
namespace Trace
variable {T : Trace d} {a : ℚ} {s : ℕ → Finset ℕ}

variable (T)

def jump (S : Finset (Fin n)) (i : ℕ) : ℕ :=
  if T.x i ∈ S ↔ T.x (i+1) ∈ S then 0 else 1

def changes (S : Finset (Fin n)) := ∑ i ∈ range T.last, T.jump S i

theorem changes_union (A B : Finset (Fin n)) :
    T.changes (A ∪ B) ≤ T.changes A + T.changes B := by
  unfold changes
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  simp only [jump,mem_union]
  grind

theorem changes_cut (A B : Finset (Fin n)) :
    T.changes (A ∩ B) ≤ T.changes A + T.changes B ∧
    T.changes (A \ B) ≤ T.changes A + T.changes B := by
  unfold changes
  rw [← sum_add_distrib]
  constructor <;> refine sum_le_sum fun i _ ↦ ?_ <;>
    simp only [jump,mem_inter,mem_sdiff] <;> grind

theorem one_side (A : Finset (Fin n)) (b : Bool) (w : ℕ → ℕ)
    (le : ∀ i, i < T.last → (T.x i ∈ A ↔ b = true) →
      (T.x (i+1) ∈ A ↔ b ≠ true) → 1 ≤ w i) :
    T.changes A ≤ 2 * (∑ i ∈ range T.last, w i) + 1 := by
  let f (i) : ℕ := if T.x i ∈ A ↔ b = true then 1 else 0
  have h (j) (hj : j ≤ T.last) : (∑ i ∈ range j, T.jump A i) + f 0 ≤
      2 * (∑ i ∈ range j, w i) + f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,sum_range_succ]
      have step : T.jump A j + f j ≤ 2 * w j + f (j+1) := by
        have := le j hj
        unfold jump f
        grind
      have := ih (by omega)
      omega
  have hm : f T.last ≤ 1 := by unfold f; split <;> omega
  exact (Nat.le_add_right ..).trans ((h _ le_rfl).trans (Nat.add_le_add_left hm _))

theorem via_suffix (h : T.Suffix A B) (sub : B ⊆ A)
    (all : ∀ j, j ≤ T.last → T.block j < k) :
    T.changes B ≤ 2*(T.changes A + k) + 1 := by
  let w (i) := T.jump A i + (T.block (i+1) - T.block i)
  have total : (∑ i ∈ range T.last, w i) ≤ T.changes A + k := by
    have delta (j) : (∑ i ∈ range j, (T.block (i+1) - T.block i)) ≤ T.block j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ]
        have : T.block j ≤ T.block (j+1) := T.monotone (Nat.le_succ j)
        omega
    unfold w changes
    rw [sum_add_distrib]
    exact Nat.add_le_add_left ((delta _).trans (all _ le_rfl).le) _
  refine (T.one_side B true w ?_).trans (by omega)
  intro i hi a b
  simp at a b
  by_cases c : T.x (i+1) ∈ A
  · have lt : T.block i < T.block (i+1) := by
      refine lt_of_le_of_ne (T.monotone (Nat.le_succ _)) fun eq ↦ b ?_
      exact h (T.block i) i (mem_filter.mpr ⟨mem_range.mpr (by omega),sub a,rfl⟩)
        (i+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),c,eq.symm⟩) (Nat.le_succ _) a
    unfold w
    omega
  simp [w,jump,sub a,c]

structure Cut (T : Trace d) (k : ℕ) (A : Finset (Fin n)) : Prop where
  form : Form d 0 A
  few : T.changes A ≤ 2*k+1

theorem cut (bound : T.t T.last < (k:ℚ)/16) (b : Bool) (u : Fin n) :
    ∃ r : ℚ, 1/8 ≤ r ∧ r ≤ 3/16 ∧ T.Cut k (ball d b u r) := by
  let l i := if b then d.dist u (T.x i) else d.dist (T.x (i+1)) u
  let h i := if b then d.dist u (T.x (i+1)) else d.dist (T.x i) u
  let w i := T.t (i+1) - T.t i
  have le (i) (_ : i ∈ range T.last) : 0 ≤ w i ∧ h i - l i ≤ w i := by
    have e : d.dist (T.x i) (T.x (i+1)) ≤ w i := T.cost i (i+1) (by omega)
    refine ⟨(d.nn ..).trans e,?_⟩
    cases b <;> simp only [l,h,Bool.false_eq_true,ite_false,ite_true] <;>
      linarith [d.tri u (T.x i) (T.x (i+1)),d.tri (T.x i) (T.x (i+1)) u]
  obtain ⟨r,lo,hi,hk⟩ := average (range T.last) l h w k le (by
    unfold w
    rw [sum_range_sub,T.start]
    linarith)
  refine ⟨r,lo,hi,Form.disk ..,?_⟩
  let err (i) : ℕ := if l i ≤ r ∧ r < h i then 1 else 0
  have total : (∑ i ∈ range T.last, err i) ≤ k := by simpa [err] using hk
  refine (T.one_side _ b err ?_).trans (by omega)
  intro i _ a c
  cases b <;> simp [ball,l,h,err] at * <;> grind

end Trace

end GroupOptimization.GeneralDeltaIP.Flow.Orders
