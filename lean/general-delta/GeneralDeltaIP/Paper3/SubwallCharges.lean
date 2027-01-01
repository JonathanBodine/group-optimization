import GeneralDeltaChallenges.Paper3WallAlgorithm

/-!
# Explicit call bound for the full binary search tree
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall.Search

open Binary Relations Function Saturation Cap Replication WallGraph Subdivision Wall
open Module (finrank)
open scoped Classical

variable {E V I : Type} {a b : E → V} {L : Submodule ℚ (E → ℚ)} {m n r t d B k : ℕ}


theorem parent_limit (t k e : ℕ) :
    allowance e (stage t (k+1)) + limit t k e + limit t k e ≤ limit t (k+1) e := by
  have trend : stage t k ≤ stage t (k+1) := by
    unfold stage
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have unit : allowance e (stage t k) ≤ allowance e (stage t (k+1)) := by
    unfold allowance
    gcongr
  have pos : 0 < 2^(k+1) := by positivity
  have expand : 2^(k+1+1)-1 = 1 + (2^(k+1)-1) + (2^(k+1)-1) := by
    rw [pow_succ]
    omega
  unfold limit
  rw [expand,Nat.add_mul,Nat.add_mul,one_mul]
  gcongr

theorem limit_mono (t k : ℕ) {e f : ℕ} (h : e ≤ f) : limit t k e ≤ limit t k f := by
  unfold limit allowance
  gcongr

theorem charge [Fintype E] (ops : Choices) (ht : 2 ≤ t) (L : Submodule ℚ (E → ℚ))
    (G : Square a b (stage t k)) :
    (run ops t ht k L G).calls ≤ limit t k (Fintype.card E) := by
  induction k generalizing E with
  | zero => simp [run,limit]
  | succ k ih =>
    have child (C : Crop a b (stage t k)) :
        (run ops t ht k (project L C.labels) C.grid).calls ≤ limit t k (Fintype.card E) :=
      (ih _ C.grid).trans (limit_mono _ _ (Fintype.card_subtype_le _))
    rw [run]
    apply le_trans _ (parent_limit _ _ _)
    split
    · dsimp only
      exact Nat.add_le_add (Nat.add_le_add_left (child _) _) (child _)
    dsimp only
    exact (Nat.add_le_add_left (child _) _).trans (Nat.le_add_right _ _)

end Subwall.Search

end GroupOptimization.GeneralDeltaIP.Paper.S3
