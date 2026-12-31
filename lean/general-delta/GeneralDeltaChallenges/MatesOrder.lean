import GeneralDeltaChallenges.MatesBase

/-! # Orienting the mate map on intervals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def oriented (b : Bool) (x y : ℕ) := if b then x < y else y < x

def follows (M : Matching n) (u v : Label n) :=
  u.2 = v.2 ∧ u.1 ≤ v.1 ∧ ∀ i : Fin n, u.1 ≤ i.castSucc → i.succ ≤ v.1 →
    adjacent (M.mate (i.castSucc,u.2)) (M.mate (i.succ,u.2))

def heading (M : Matching n) (u : Label n) : Bool :=
  decide (∃ i : Fin n, u.1 = i.castSucc ∧ index (M.mate u) < index (M.mate (i.succ,u.2)))

def NoBacktrack : Prop :=
  ∀ {n : ℕ} (v : Fin (n+1) → ℕ), Injective v →
    ∀ a b : Fin (n+1), a < b →
    (∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b →
      v i.castSucc + 1 = v i.succ ∨ v i.succ + 1 = v i.castSucc) →
    (v a + b.val = v b + a.val ∧
      ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → v i.castSucc < v i.succ) ∨
    (v a + a.val = v b + b.val ∧
      ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → v i.succ < v i.castSucc)

def Follows : Prop :=
  ∀ {n : ℕ} (M : Matching n) (u v : Label n), follows M u v →
    (primary M v → primary M u) ∧
    (index u < index v → oriented (heading M u) (index (M.mate u)) (index (M.mate v))) ∧
    (∀ w, follows M v w → index v < index w → heading M v = heading M u)

end GroupOptimization.GeneralDeltaIP.Mates
