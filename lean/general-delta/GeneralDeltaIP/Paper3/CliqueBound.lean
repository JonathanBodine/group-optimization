import GeneralDeltaIP.Paper3.CliquePacking

/-!
# The numerical recurrence in Lemma 3.8
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

theorem price (p k : ℕ) (hp : 1 ≤ p) :
    k * radius p + 1 + p * (ballCost k (radius p + radius p) +
      ballCost k (radius p + radius p)) ≤ (66*k + 8)*2^15*p^5 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
  simp only [radius,Slots,Fintype.card_prod,Fintype.card_fin,ballCost]
  ring_nf
  omega

theorem allowance (k d p : ℕ) (hd : 1 ≤ d) (hp : p = 2^d) :
    k * radius p + 1 + p * (ballCost k (radius p + radius p) +
      ballCost k (radius p + radius p)) ≤ (66*k + 8) * 2^(5 + 37*d) := by
  subst p
  apply le_trans (price _ _ (Nat.one_le_pow _ _ (by decide : 0 < 2)))
  rw [mul_assoc,← pow_mul,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem positive (k : ℕ) : 1 ≤ cliqueBound (k+1) := by
  cases k with
  | zero => exact (by decide : 1 ≤ 6)
  | succ k =>
    rw [cliqueBound]
    exact le_trans (by omega : 1 ≤ 503 + cliqueBound (k+1)) (le_max_left _ _)


theorem virtual_ball {M E : Type} [Fintype M] [DecidableEq M] [Fintype E]
    {U : Space E} {A : Mat M E} {k : ℕ} (shows : Shows U A) (full : Complete A)
    (budget : nonregularity U ≤ k) (z : Bits M) (r : ℕ) :
    Covered A (fun e ↦ wt (A.col e + z) ≤ r) (ballCost k (r+r)) := by
  by_cases h : ∃ c, wt (A.col c + z) ≤ r
  · obtain ⟨c,hc⟩ := h
    exact (ball shows full budget c (r+r)).mono
      (fun e he ↦ (through _ _ _).trans (Nat.add_le_add he hc)) le_rfl
  exact ⟨⊥,by simp,fun e he ↦ (h ⟨e,he⟩).elim⟩

theorem bounded (k : ℕ) : Bound k (cliqueBound k) := by
  induction k with
  | zero =>
    intro M E _ _ _ U A shows full budget
    exact light_columns.mono (fun e _ ↦ zero_flag shows full (by omega) e) le_rfl
  | succ k ih =>
    intro M E _ _ _ U A shows full budget
    cases k with
    | zero => exact one_flag shows full budget
    | succ k =>
      let p := 2 ^ cliqueBound (k+1)
      let r := radius p
      have cost := (allowance (k+2) (cliqueBound (k+1)) p (positive k) rfl).trans
        (le_max_right (503 + cliqueBound (k+1)) _)
      rw [cliqueBound]
      by_cases small : ∀ e, wt (A.col e) ≤ r
      · exact (small_columns shows full budget (P := fun _ ↦ True) (r := r)
          (fun e _ ↦ small e)).mono (fun _ h ↦ h) ((Nat.le_add_right _ _).trans cost)
      push Not at small
      obtain ⟨c,hc⟩ := small
      obtain ⟨D,hd,cover⟩ := cover_by_balls c (packing ih (p := p) rfl shows full budget c hc)
      let P d e := wt (A.col e + A.col d) ≤ r ∨ wt (A.col e + (A.col d + A.col c)) ≤ r
      have balls (d : E) (_ : d ∈ D) : Covered A (P d)
          (ballCost (k+2) (r+r) + ballCost (k+2) (r+r)) :=
        (virtual_ball shows full budget (A.col d) r).union
          (virtual_ball shows full budget (A.col d + A.col c) r)
      exact (union_many D balls).mono (fun e _ ↦ cover e)
        ((Nat.mul_le_mul_right _ hd).trans ((Nat.le_add_left _ _).trans cost))

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
