import GeneralDeltaIP.AstraWalks.Robust
import GeneralDeltaIP.AstraWalks.GrowthMW

/-! # Deterministically sampling a multiplicative-weights list from a fractional packing

The implementation has no shortest-path tie convention: a fractional
packing supplies a polynomial-size menu. Select any entry at or below
the weighted average at each round.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GainGraphs GroupSFM GroupSFM.Machine GroupConstrainedIP Paper.S6.Tolls NetworkOpt
open scoped Classical

structure Lottery (g c : ℕ) where
  J : Job g
  U : CycleList J.D.D
  light : Light J.D ⊥ (J.a.val 0) (cycleBudget g c) U

namespace Lottery

variable {g c : ℕ} (L : Lottery g c)

def test (u : Fin L.J.n → ℚ) (i : Fin L.U.count) :=
  cycleBudget g c * (∑ v ∈ (L.U.C i).verts, u v) ≤ ∑ v, u v

theorem mass : 0 < L.U.count := by
  by_contra! h
  have z : IsEmpty (Fin L.U.count) := ⟨fun i ↦ h.not_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have bad := L.light.2.1
  simp at bad
  exact (cycleBudget_pos g c).ne' bad

theorem order : 0 < L.J.n := by
  obtain ⟨v,_⟩ := vertex (L.U.C ⟨0,L.mass⟩)
  exact Nat.zero_lt_of_lt v.isLt

theorem can (u : Fin L.J.n → ℚ) (nn : 0 ≤ u) : ∃ i, L.test u i := by
  by_contra! none
  have more (i) := lt_of_not_ge (none i)
  let w := L.U.mass.val
  let m := ∑ v, u v
  let b : ℚ := cycleBudget g c
  have hb : 0 < b := by unfold b; exact_mod_cast cycleBudget_pos g c
  have cost : ∑ i, w i * (∑ v ∈ (L.U.C i).verts, u v) ≤ m := by
    have mask (i) : (∑ v ∈ (L.U.C i).verts, u v) =
        ∑ v, if v ∈ (L.U.C i).verts then u v else 0 := by simp
    simp_rw [mask,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    refine sum_le_sum fun v _ ↦ ?_
    rw [← sum_filter,← sum_mul]
    exact (mul_le_mul_of_nonneg_right (L.light.2.2 v)
      (show 0 ≤ u v from nn v)).trans (one_mul _).le
  have low : b * m ≤ ∑ i, w i * m := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right L.light.2.1 (sum_nonneg fun v _ ↦ nn v)
  have high : ∑ i, w i * m < ∑ i, w i * (b * ∑ v ∈ (L.U.C i).verts, u v) :=
    sum_lt_sum_of_nonempty ⟨⟨0,L.mass⟩,mem_univ _⟩ fun i _ ↦
      mul_lt_mul_of_pos_left (more i) (L.light.1 i).2.2
  simp_rw [mul_left_comm _ b,← mul_sum] at high
  exact (low.trans_lt high).not_ge (mul_le_mul_of_nonneg_left cost hb.le)

def weights (x : Fin L.J.n → ℕ) (v : Fin L.J.n) := (2 : ℚ)^x v

theorem feasible (x : Fin L.J.n → ℕ) : ∃ i, L.test (L.weights x) i :=
  L.can _ (fun v ↦ by change 0 ≤ (2 : ℚ)^x v; positivity)

def draw (x : Fin L.J.n → ℕ) := Machine.pick (L.feasible x)

def count : ℕ → Fin L.J.n → ℕ
  | 0 => 0
  | i+1 =>
    let x := count i
    fun v ↦ if v ∈ (L.U.C (L.draw x)).verts then x v + 1 else x v

def state (i : ℕ) := L.weights (L.count i)
def result (i : Fin (cycleBudget g c * L.J.n)) := L.U.C (L.draw (L.count i))

theorem count_le (i : ℕ) (v : Fin L.J.n) : L.count i v ≤ i := by
  induction i with
  | zero => simp [count]
  | succ i ih => simp only [count]; split <;> omega

theorem step (i : ℕ) :
    L.state (i+1) = MW.doubleOn (L.state i) (L.U.C (L.draw (L.count i))).verts := by
  funext v
  simp only [state,weights,count,MW.doubleOn]
  split <;> simp [pow_succ,mul_two]

theorem thin : Thin L.J.D.price.val (L.J.a.val 0) L.result := by
  constructor
  · intro i
    have h := L.light.1 (L.draw (L.count i))
    exact ⟨by simpa only [result,AddSubgroup.mem_bot] using h.1,h.2.1⟩
  exact MW.frequency (u := L.state) (threshold_pos g c c) rfl (by ext; simp [state,weights,count])
    (fun i ↦ L.step i) (fun i ↦ Machine.pick_spec (L.feasible (L.count i)))

end Lottery
end GroupOptimization.GeneralDeltaIP.AstraWalks
