import GeneralDeltaChallenges.RationalWallOrientation

/-! # Completing a prescribed labelled projection without losing any physical coordinate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall

def On (L : Submodule ℚ (E → ℚ)) (r : ℕ) :=
  ∃ (D : Link r → ℕ) (s : Steps D → Bool) (f : Steps D → E),
    Injective f ∧ copies L f = signed D s

def Given [Fintype E] (L : Submodule ℚ (E → ℚ)) (r a b c : ℕ) :=
  ∃ (D : Link r → ℕ) (s : Steps D → Bool) (F : Type) (_ : Fintype F) (e : F ⊕ Steps D ≃ E),
    copies (copies L e) Sum.inr = signed D s ∧ Located D (copies (modTwo L) e) a b c

def Labelled : Prop :=
  ∀ d p, 2 ≤ d → 5 ≤ p → ∃ a b c r₀ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 10 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ d → On L r → ¬ HasMinor (modTwo L) (Clique.gradient p) → Given L r a b c

end GroupOptimization.GeneralDeltaIP.RationalWall
