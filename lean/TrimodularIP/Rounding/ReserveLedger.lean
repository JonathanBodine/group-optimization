import TrimodularIP.Rounding.Reserve

/-! # Cumulative reserve charges over the actual passes in Lemma 8.9 -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Batching.System

open Circuits Matrix Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] {n : ℕ}

/-- A sequence of capped passes, indexed by initial scale, list and total,
final list and total, and the cumulative weight of newly expensive rays.
Each step records the full decomposition u before any filtering. -/
inductive Ledger (X : System ι κ n) (T : ℝ) :
    ℝ → Rays n → (Fin n → ℝ) → Rays n → (Fin n → ℝ) → ℝ → Prop where
  | finish {s t : Rays n} {w : Fin n → ℝ} {N : ℕ}
      (hd : 0 < 1/T) (hs : X.ListOK s) (ht : t ≤ s)
      (hcap : 1/T * N = T) (hsize : t.card = min N s.card) :
      Ledger X T (1/T) s w t w 0
  | step {s t u b : Rays n} {w v : Fin n → ℝ} {N : ℕ} {d e paid : ℝ}
      (hd : 0 < d) (hs : X.ListOK s) (ht : t ≤ s)
      (hcap : d * N = T) (hsize : t.card = min N s.card)
      (hu : ∀ r ∈ u, PositionRay X.D r ∧
        (X.H (realVec r) = 0 ∨ X.H (realVec r) = X.q))
      (hp : X.Pass t (X.keep u) ((2 : ℝ) • totalVec u) e)
      (tail : Ledger X T (2*d) (X.keep u)
        (w + d • ((2 : ℝ) • totalVec u - totalVec t)) b v paid) :
      Ledger X T d s w b v (2*d * (X.expensive u).card + paid)

variable {X : System ι κ n} {T d paid : ℝ} {s b : Rays n} {w v : Fin n → ℝ}

/-- The transfers at caps and the additions of neutral rays cannot cancel
a charge from an earlier scale. -/
theorem Ledger.telescope (h : X.Ledger T d s w b v paid) :
    0 ≤ paid ∧ X.L (reserve d s w) + X.ε * paid ≤ X.L (reserve (1/T) b v) := by
  induction h with
  | finish hd hs ht _ _ =>
    exact ⟨le_rfl,by rw [mul_zero,add_zero];exact trim_loss hs ht hd⟩
  | step hd hs ht _ _ hu _ _ ih =>
    refine ⟨add_nonneg (by positivity) ih.1,?_⟩
    rw [mul_add,← add_assoc]
    exact (add_le_add_left (reserve_step hs ht hd hu) _).trans ih.2

/-- All newly expensive entries together weigh at most twice the
reciprocal loss threshold, without counting the initial discard. -/
theorem Ledger.expense_bound (h : X.Ledger T d s w b v paid)
    {E F : ℝ} (hs : X.Stage T d s w E) (hb : X.Stage T (1/T) b v F)
    (hd : 0 < d) (ht : 0 < T) :
    0 ≤ paid ∧ X.ε * paid ≤ X.L (reserve (1/T) b v) ∧
      X.L (reserve (1/T) b v) ≤ X.L v ∧ X.L v ≤ 2 ∧ paid ≤ 2 / X.ε := by
  obtain ⟨hn,he⟩ := h.telescope
  have hpaid := (le_add_of_nonneg_left (hs.reserve_bounds hd).1).trans he
  have hL := (hb.reserve_bounds (by positivity)).2
  refine ⟨hn,hpaid,hL,hb.loss,?_⟩
  rw [le_div_iff₀ X.threshold_pos,mul_comm]
  exact hpaid.trans (hL.trans hb.loss)

end GroupOptimization.TrimodularIP.Batching.System
