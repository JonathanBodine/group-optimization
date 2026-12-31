import GeneralDeltaChallenges.SignLiftExtract
import GeneralDeltaChallenges.WallStart

/-! # Starting compression with all three localization conclusions in either polarity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

open Wall Device

def Ready : Prop :=
  ∀ d p, 2 ≤ d → 5 ≤ p → ∃ a b c r₀ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 10 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∃ n, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      rho L ≤ d → ¬ HasMinor (modTwo L) (Clique.gradient p) →
      ¬ HasMinor (dual (modTwo L)) (Clique.gradient p) →
      HasMinor (modTwo L) (Grid.gradient n) →
        Given L r a b c ∨ Given (dual L) r a b c

def First (P : Pattern) :=
  ∀ d p g, Settings d p g → ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c →
    ∀ need : ℕ → ℕ, ∃ H r₁ : ℕ, ∀ r, r₁ ≤ r →
    ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
      Test d p g L → Given L r a b c →
        ∃ h ≤ H, ∃ (M : Type) (_ : Fintype M) (V W : Space M),
          Step (modTwo L) V h ∧ distance V W ≤ h ∧ P W (need h)

def FirstStep : Prop := ∀ P : Pattern, First (@P) → Start (@P)

def FromDisplay : Prop := ∀ P : Pattern, First (@P) → Finish (@P) → Clique.Excluded

end GroupOptimization.GeneralDeltaIP.RationalWall
