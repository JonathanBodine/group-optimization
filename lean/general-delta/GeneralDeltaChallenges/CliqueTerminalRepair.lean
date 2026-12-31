import GeneralDeltaChallenges.CliqueUndo

/-! # Repairing a clique of terminal potentials with extra dependent terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M I T V : Type} {U X : Space E} {B H : Relations.Rel E M}
    {b D : ℕ} {p : M → M} {q : Arc M → E}
    {φ : I → M} {a : Set M}

def Captured [Fintype E] (B : Relations.Rel E M) (w : Bits E) :=
  ∀ z ∈ B, marks E M z = 0 → w ⬝ᵥ phys E M z = 0

def insideWords (B : Relations.Rel E M) [Fintype E] [Fintype M] :=
  (dual B).map (phys E M)

/-- Every minimal physical word determined by the marks reads a pair.
This property also applies on an arbitrary subset of the physical labels. -/
def SimpleWords [Fintype E] [Fintype M] (B : Relations.Rel E M) :=
  ∀ w, Pair.Elementary (insideWords B) w →
    ∃ i j : M, ∀ x ∈ B, w ⬝ᵥ phys E M x = x (.inr i) + x (.inr j)

def Keyed [Fintype E] [Fintype M] (B : Relations.Rel E M) (p : M → M) :=
  B.map (marks E M) = Replication.copies ⊤ p ∧ SimpleWords B

def ReadPair : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] [Nonempty M] (B : Relations.Rel E M),
    Sum.elim (0 : Bits E) (1 : Bits M) ∈ B → PairGen (dual B) →
      SimpleWords B ∧ ∀ w, w ∈ insideWords B ↔ Captured B w

def Anchor : Prop :=
  ∀ {I M : Type} [Fintype I] [Fintype M] (p : I → M)
    (h : Bits M →ₗ[ZMod 2] ZMod 2),
    4 ≤ (Set.range p).ncard →
    (∀ i, ∃ a b, ∀ v, h v + v (p i) = v (p a) + v (p b)) →
    ∃ j, ∀ v, h v = v (p j)

def TerminalRepair : Prop :=
  ∀ D b, RepairAt D b → ∀ {E M : Type} [Fintype E] [Fintype M]
    (U : Space E) (B : Relations.Rel E M) (q : Arc M → E),
    WithCap D U → Potentials U B q → b+4 ≤ finrank (ZMod 2) (B.map (marks E M)) →
    ∃ H : Relations.Rel E M, H ≤ B ∧ finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b ∧
      Sum.elim (0 : Bits E) (1 : Bits M) ∈ H ∧ ∃ p, Keyed H p

end GroupOptimization.GeneralDeltaIP.Clique
