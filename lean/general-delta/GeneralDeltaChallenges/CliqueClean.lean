import GeneralDeltaChallenges.CliqueAffine
import GeneralDeltaChallenges.Relations

/-! # Using clique potentials to bound clean sections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations

variable {E M : Type}

/-- Joint space of physical words and their vertex potentials. -/
structure Potentials (U : Space E) (B : Relations.Rel E M) (q : Arc M → E) : Prop where
  columns : B.map (phys E M) = U
  constant : Sum.elim (0 : Bits E) (1 : Bits M) ∈ B
  edges : ∀ x ∈ B, ∀ e : Arc M, x (.inl (q e)) = x (.inr e.val.1) + x (.inr e.val.2)

def CleanBound : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M]
    (L : Submodule ℚ (E → ℚ)) (B : Relations.Rel E M) (q : Arc M → E),
    rho L ≤ D → Potentials (modTwo L) B q →
    ∀ X, Section (dual B) X → Clean X → (active X).ncard ≤ b

/-- Repair by restricting row words. On the column side this quotients
by a bounded-dimensional kernel. Pair generation is required after
every choice of pins in the physical labels. -/
def Repair : Prop :=
  ∀ D : ℕ, 2 ≤ D → ∃ b : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M]
    (L : Submodule ℚ (E → ℚ)) (B : Relations.Rel E M) (q : Arc M → E),
    rho L ≤ D → Potentials (modTwo L) B q → B.map (marks E M) = ⊤ →
    ∃ B' : Relations.Rel E M, B' ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) B' + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ B' ∧ PairGen (dual B')

end GroupOptimization.GeneralDeltaIP.Clique
