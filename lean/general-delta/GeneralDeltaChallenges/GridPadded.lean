import GeneralDeltaChallenges.GridConnect

/-! # Keeping positions on the ground set through deletion and contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E]

/-- A deletion makes the removed positions free coordinates. The projection
off these labels is unchanged, and the operation is dual to pinning. -/
def free (U : Space E) (D : Set E) := dual (center (dual U) D)

def GridLive : Prop :=
  ∀ n : ℕ, ∀ e : Edge n, (∃ x ∈ gradient n, x e ≠ 0) ∧ (∃ y ∈ dual (gradient n), y e ≠ 0)

def PaddedExclusion : Prop :=
  ∀ {E : Type} [Fintype E] (n : ℕ) (U : Space E) (D : Set E), OmitBoth n U →
    OmitBoth n (center U D) ∧ OmitBoth n (free U D)

def FreeRank : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (D S : Set E),
    rk (free U D) S = rk U (S \ D) + (S ∩ D).ncard

def LinkLoss : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T D : Set E) (k : ℕ),
    Connects U S T k →
      Connects (center U D) S T (k - D.ncard) ∧ Connects (free U D) S T (k - D.ncard)

def Outward : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S T D : Set E) (k : ℕ),
    Connects (free U D) S T k → Connects U S T k

end GroupOptimization.GeneralDeltaIP.Grid
