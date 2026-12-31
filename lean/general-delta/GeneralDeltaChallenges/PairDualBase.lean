import GeneralDeltaChallenges.MatesBase

/-! # Matching discrepancies and orthogonal subspaces -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairDual

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def delta (M : Matching n) (v : Bits (Label n)) : Bits (Label n) :=
  fun i ↦ v i + v (M.mate i)

def SelfDual : Prop :=
  ∀ {n : ℕ} (M : Matching n),
    ∃ D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n), (∀ v, D v = delta M v) ∧
    Binary.dual (LinearMap.ker D) = LinearMap.ker D

def DualCount : Prop :=
  ∀ {n : ℕ} (D : Bits (Label n) →ₗ[ZMod 2] Bits (Label n))
    (U : Space (Label n)), Binary.dual (LinearMap.ker D) = LinearMap.ker D →
    finrank (ZMod 2) U = n+1 →
    Nat.card ↥((Binary.dual U).map D) = Nat.card ↥(U.map D)

def DualDefects : Prop :=
  ∀ {n : ℕ} (M : Matching n) (f g : Bits (Fin (n+1)) → Bits (Label n)),
    Injective f → (∀ x y, f (x+y) = f x + f y) → (∀ x y, f x ⬝ᵥ g y = 0) →
    (Set.range (delta M ∘ g)).ncard ≤ (Set.range (delta M ∘ f)).ncard

end GroupOptimization.GeneralDeltaIP.PairDual
