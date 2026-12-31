import GeneralDeltaChallenges.RationalWallLocal

/-! # Allowing either orientation on every step of the rational wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

def turn (s : E → Bool) : (E → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun x e := if s e then -x e else x e
  map_add' x y := by ext e; by_cases h : s e <;> simp [h]; abel
  map_smul' c x := by ext e; by_cases h : s e <;> simp [h]

def Reorient : Prop :=
  ∀ {E : Type} [Fintype E] (s : E → Bool) (L : Submodule ℚ (E → ℚ)),
    spectrum (L.map (turn s)) = spectrum L ∧ modTwo (L.map (turn s)) = modTwo L

open Wall

def signed (D : Link r → ℕ) (s : Steps D → Bool) :=
  (paths ℚ (lo r) (hi r) D).map (turn s)

def Oriented : Prop :=
  ∀ d p, 2 ≤ d → 5 ≤ p → ∃ a b c r₀ : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 10 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (s : Steps D → Bool),
      rho L ≤ d → copies L Sum.inr = signed D s →
      ¬ HasMinor (modTwo L) (Clique.gradient p) → Located D (modTwo L) a b c

end GroupOptimization.GeneralDeltaIP.RationalWall
