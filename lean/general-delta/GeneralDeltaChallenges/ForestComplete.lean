import GeneralDeltaChallenges.ForestSector

/-! # A single comparison on all the original labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open StarRepair Subdivision

variable {V E I J : Type} {T : Tree V} {x y z u v t s : V}
    {H : Finset V} {D : Set V} {b d k n r : ℕ}

variable {a z : E → V} {A : Fin 4 → Finset V} {M : Fin 4 → V → E → ℚ}
    {L : Submodule ℚ (E → ℚ)} {P : Set E}

def LocalMatch : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {D k b : ℕ}
    (a z : E → V) (L : Submodule ℚ (E → ℚ)), rho L ≤ D →
    distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∀ (A : Fin 4 → Finset V) (M : Fin 4 → V → E → ℚ), Atlas L a z A M b →
    ∀ (T : Tree V) (P : Set E), Sector a z A T P →
    let d := k + Nat.log 2 D + 4*b
    ∃ X : V → P → ℚ, Marked (a ∘ Subtype.val) (z ∘ Subtype.val) (removed A) X ∧
      distance (project L P) (generated X) ≤ d + joinBound d

def editBound (D k : ℕ) :=
  let b := 4 * (D * budget D k)
  let d := k + Nat.log 2 D + b
  2*b + 3*(k + Nat.log 2 D) + (2*(d + joinBound d) + 2*d)

def Comparison : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {D k : ℕ}
    (a z : E → V) (L : Submodule ℚ (E → ℚ)), rho L ≤ D →
    distance (modTwo L) (tension (ZMod 2) a z) ≤ k →
    ∃ (S : Finset V) (M : V → E → ℚ),
      S.card ≤ 4 * (D * budget D k) ∧ Marked a z S M ∧
      distance L (generated M) ≤ editBound D k

end GroupOptimization.GeneralDeltaIP.ForestLift
