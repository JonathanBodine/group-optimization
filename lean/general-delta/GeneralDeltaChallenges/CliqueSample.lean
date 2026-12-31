import GeneralDeltaChallenges.CliqueTerminalRepair

/-! # Independent terminal evaluations and restoring the other points -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M I T V : Type} {U X : Space E} {B H : Relations.Rel E M}
    {b D : ℕ} {p : M → M} {q : Arc M → E}
    {φ : I → M} {a : Set M}

def sample (E : Type) {M : Type} (a : Set M) : Bits (E ⊕ M) →ₗ[ZMod 2] Bits a :=
  (restrictCoords (ZMod 2) a).comp (marks E M)

def Sampled [Fintype E] [Fintype M] (H : Relations.Rel E M) (a : Set M) (p : a → a) :=
  H.map (sample E a) = Replication.copies ⊤ p ∧
    (∀ x ∈ H, sample E a x = 0 → marks E M x = 0) ∧
    4 ≤ (Set.range p).ncard

def SamplePairs [Fintype E] [Fintype M] (H : Relations.Rel E M) (a : Set M) :=
  ∀ w, Pair.Elementary (insideWords H) w →
    ∃ i j : a, ∀ x ∈ H, w ⬝ᵥ phys E M x = x (.inr i.val) + x (.inr j.val)

def RepairSample : Prop :=
  ∀ D b, RepairAt D b → ∀ {E M : Type} [Fintype E] [Fintype M]
    (U : Space E) (B : Relations.Rel E M) (q : Arc M → E),
    WithCap D U → Potentials U B q → b+4 ≤ finrank (ZMod 2) (B.map (marks E M)) →
    ∃ H : Relations.Rel E M, H ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ H ∧
      ∃ (a : Set M) (p : a → a), Sampled H a p ∧ SamplePairs H a

def RestoreTerminals : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (H : Relations.Rel E M)
    (a : Set M) (p : a → a), Sampled H a p → SamplePairs H a →
    (∀ i j : M, i ≠ j → ∃ e : E, ∀ x ∈ H, x (.inl e) = x (.inr i) + x (.inr j)) →
    ∃ r : M → M, Keyed H r

end GroupOptimization.GeneralDeltaIP.Clique
