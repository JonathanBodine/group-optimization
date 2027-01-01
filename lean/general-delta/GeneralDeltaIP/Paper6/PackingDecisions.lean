import GeneralDeltaIP.Paper6.PackingSupport
import GeneralDeltaIP.StableValue.Basic

/-! # Ruling out infeasible and unbounded replies to the packing LP -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Matrix Polyhedra IP

variable {n m : ℕ} {G : Stable.Graph (Fin n)} {w : Fin n → ℤ}
    {T : Fin m → Item (Fin n)} {x : Fin m → ℚ}


open WalkLP
open private last_arc from GeneralDeltaIP.WalkUnit.Pulse

theorem has_tail {I : Item (Fin n)} (valid : I.valid G ∨ I = blank) (h : I.cycle) :
    ∃ v, I.visits v := by
  rcases valid with ok|rfl
  · obtain ⟨v,b,t⟩ := ((ite_eq_left h) ▸ ok.2).1
    obtain eq|⟨u,e⟩ := last_arc t.1
    · cases b <;> simp at eq
    exact ⟨u.1,_,e,.inl rfl⟩
  exact False.elim (Bool.false_ne_true h)

theorem bounded (valid : ∀ j, (T j).valid G ∨ T j = blank)
    (h : overQ (mat T) *ᵥ x ≤ 0) : intVec ℚ (gain T) ⬝ᵥ x ≤ 0 := by
  have hi (i : Line n m) : (overQ (mat T) *ᵥ x) ((lines n m).e.symm i) ≤ 0 := h _
  have nn (j) : 0 ≤ x j := by simpa [mat_eval] using hi (.inl j)
  rw [dot_rhs]
  refine sum_nonpos fun j _ ↦ ?_
  split
  · next a =>
      obtain ⟨v,hv⟩ := has_tail (valid j) a
      have low : fill T x v ≤ 0 := by
        simpa [mat_eval] using hi (.inr (.inl v))
      have comp := single_le_sum (s := univ)
        (f := fun j ↦ if (T j).visits v then x j else 0)
        (fun j _ ↦ by split; exacts [nn j,le_rfl]) (mem_univ j)
      exact (by simpa [hv,fill] using comp : x j ≤ fill T x v).trans low
  exact le_rfl

theorem no_farkas {Z : Solution (Fin n)} (s : Supported G univ w)
    (simple : ∀ v, ¬ G.adj v v) {y} :
    ¬ Farkas (mat (menu G Z)) (intVec ℚ (rhs (slots n).n w)) y := by
  rintro ⟨nn,eq,bad⟩
  obtain ⟨μ,loads,hw⟩ := s
  rw [weighted] at bad
  have bound : 0 ≤ ∑ v, Stable.mass μ v * price y v := by
    rw [chargeSum]
    apply sum_nonneg
    intro u _
    apply sum_nonneg
    intro v _
    by_cases zero : μ u v = 0
    · simp [zero]
    have adj := (loads.supported u v zero).2.2
    obtain ⟨j,hj⟩ := edge_index Z adj
    have ne : u ≠ v := by rintro rfl; exact simple _ adj
    have t := congrFun eq j
    rw [transpose_eval,hj,edge_charge _ ne,Pi.zero_apply,sub_eq_zero] at t
    exact mul_nonneg (loads.nonneg u v) (t.symm ▸ nn _)
  simp_rw [hw] at bound
  exact bad.not_ge (by simpa [mul_comm] using bound)

theorem covers_of_dual {y : Fin (count n m) → ℚ} (nn : 0 ≤ y)
    (eq : (overQ (mat T))ᵀ *ᵥ y = intVec ℚ (gain T)) : Covers T (price y) := by
  intro j
  have e := congrFun eq j
  rw [transpose_eval] at e
  have r : intVec ℚ (gain T) j = reward (T j) := by simp [intVec,gain,reward]
  rw [← r,← e]
  exact sub_le_self _ (nn _)

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
