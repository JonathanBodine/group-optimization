import GeneralDeltaChallenges.RationalWallOrientation

/-!
# Theorem 3.19 — a localized display with a proportional regular square
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Localization

open Cap Saturation Replication Subdivision Wall Tracks Perimeter PortCut Patchwork
open PotentialTable TableRegion


/-- T is the graph of the map from physical coefficients z to the
vertex coefficients Pz. Each part has its own summand of the graph. -/
def Parts {F V H : Type} [Fintype H] (T : Relations.Rel F V) (q : F → H) :=
  ∀ z ∈ T, ∃! y : H → Bits (F ⊕ V),
    (∀ j, y j ∈ T ∧ ∀ f, q f ≠ j → y j (.inl f) = 0) ∧ ∑ j, y j = z

def Reading {F : Type} [Fintype F] {r : ℕ} (D : Link r → ℕ)
    (T : Relations.Rel F (Mark D)) (U : Relations.Rel F (Steps D)) :=
  ∀ w x, Sum.elim w x ∈ U ↔ ∃ u,
    diff (ZMod 2) (source (lo r) D) (target (hi r) D) u = x ∧
    ∀ z ∈ T, phys F (Mark D) z ⬝ᵥ w = marks F (Mark D) z ⬝ᵥ u

/-- The window uses integer inequalities with the denominator cleared,
including when r is odd. The common exceptional vertex is at (2,1). -/
def Local {F : Type} [Fintype F] {r : ℕ} (D : Link r → ℕ)
    (U : Relations.Rel F (Steps D)) (a b : ℕ) (ε : ℚ) :=
  ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F (Mark D)) (q : F → H)
    (B : Set (Site r)) (o : Site r) (x y n : ℕ),
    Faithful T ∧ EvenMarks T ∧ Parts T q ∧ Reading D T (wallSpace D T) ∧
    distance U (wallSpace D T) ≤ b ∧ B.ncard ≤ a ∧
    (∀ j, (∃ P ∈ window r, P ∉ B ∧ Active D T q j P) →
      ∀ P Q, P ∉ B → Q ∉ B → Active D T q j P → Active D T q j Q → far a P Q) ∧
    remote o ∧ 1 ≤ n ∧ ε * r ≤ n ∧ room r x y n ∧ square r x y n ⊆ window r ∧
    Disjoint (square r x y n) B ∧ Patch D T q (square r x y n) o a ∧
    Both (wallSpace D T) (region D T q (square r x y n))

/-- Theorem 3.19. Physical labels precede wall steps in the direct sum.
Each step may be oriented separately. -/
def LocalizedDisplay : Prop :=
  ∀ d p, 2 ≤ d → 5 ≤ p → ∃ a b r₀ : ℕ, ∃ ε : ℚ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ r₀ ∧ 0 < ε ∧
    ∀ r, r₀ ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (s : Steps D → Bool),
      rho L ≤ d → copies L Sum.inr = RationalWall.signed D s →
      ¬ HasMinor (modTwo L) (Clique.gradient p) → Local D (modTwo L) a b ε

end Localization

end GroupOptimization.GeneralDeltaIP.Paper.S3
