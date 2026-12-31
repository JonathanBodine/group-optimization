import GeneralDeltaChallenges.SignPairs
import GroupOptimization.TU.Basic

/-! # Ratios of local signings along chains of unoccupied columns -/

namespace GroupOptimization.GeneralDeltaIP.SignTable

open Matrix
open scoped Classical

variable {n : ℕ} {S : Finset (Fin n)} {x : Fin n → ℤ}

private theorem entry_zero (h : Signs S x) (i : Fin n) : x i = 0 ↔ i ∉ S := by
  have val := h i
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi] at val
    exact ⟨fun eq ↦ by simp [eq] at val,fun off ↦ (off hi).elim⟩
  rw [ite_eq_right hi] at val
  exact ⟨fun _ ↦ hi,fun _ ↦ val⟩

private theorem first {r : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (x : Fin n → ℤ) (j) :
    stack B x 0 j = x j := rfl

private theorem rest {r : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) (x : Fin n → ℤ)
    (i : Fin r) (j) : stack B x i.succ j = B i j := rfl

private theorem scalar (v s t : ℤ) (ne : v ≠ 0) (eq : v = s * v * t) : s * t = 1 := by
  apply mul_left_cancel₀ ne
  rw [mul_one,← mul_assoc,mul_comm v s]
  exact eq.symm

theorem pairRatio : PairRatio := by
  intro r n B S x y sx sy lx ly a ha b hb j path last
  by_cases eq : a = b
  · rw [eq]
  have pat (i k) : mask S a b (stack B x) i k = 0 ↔ mask S a b (stack B y) i k = 0 := by
    cases i using Fin.cases with
    | zero =>
      by_cases hk : allowed S a b k <;> simp [mask,first,hk,entry_zero sx,entry_zero sy]
    | succ i => simp [mask,rest]
  obtain ⟨s,t,sign⟩ := Polyhedra.uniqueSigning _ _ _ _ (lx a ha b hb eq) (ly a ha b hb eq) pat
  have same {u v} (hu : allowed S a b u) (hv : allowed S a b v)
      (edge : touch B u v) : (t u : ℤ) = t v := by
    obtain ⟨i,left,right⟩ := edge
    have old (k) (hk : allowed S a b k) (nz : B i k ≠ 0) :
        (s i.succ : ℤ) * t k = 1 := by
      apply scalar (B i k) _ _ nz
      simpa [mask,rest,hk] using sign i.succ k
    exact mul_left_cancel₀ (s i.succ).ne_zero ((old u hu left).trans (old v hv right).symm)
  have start : allowed S a b a := Or.inr (Or.inl rfl)
  have stop : allowed S a b b := Or.inr (Or.inr rfl)
  have along (k) (p : tail B S a k) : allowed S a b k ∧ (t a : ℤ) = t k := by
    induction p with
    | refl => exact ⟨start,rfl⟩
    | tail _ edge ih =>
      exact ⟨Or.inl edge.2,ih.2.trans (same ih.1 (Or.inl edge.2) edge.1)⟩
  obtain ⟨ok,prev⟩ := along j path
  have finish := prev.trans (same ok stop last)
  have ratio (k) (hk : k ∈ S) (allowedK : allowed S a b k) :
      x k * y k = (s 0 : ℤ) * t k := by
    have top : y k = (s 0 : ℤ) * x k * t k := by
      simpa [first,mask,allowedK] using sign 0 k
    have abs := sx k
    rw [ite_eq_left hk] at abs
    rw [top]
    rcases (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp abs with h|h <;> simp [h]
  rw [ratio a ha start,ratio b hb stop,finish]

end GroupOptimization.GeneralDeltaIP.SignTable
