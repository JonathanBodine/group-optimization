import GeneralDeltaChallenges.PortFundamental

/-! # Residual directions on arbitrary private bases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Finset Matrix Module Function
open Binary Schur PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p t : ℕ}

/-- A zero or one dimensional interface can be padded with zero public columns. -/
def complete (K : Submodule ℚ (E → ℚ)) (f g : Form E) (u v : Fin t → ℚ) :=
  (u = 0 ∧ v = 0) ∨
  (v = 0 ∧ active K f ∧ ¬ active K g) ∨
  (active K f ∧ active K g ∧ active K (f-g))

def sends (K : Submodule ℚ (E → ℚ)) (B : Matrix (Fin t) E ℚ)
    (f g : Form E) (u v : Fin t → ℚ) :=
  ∀ x ∈ K, B *ᵥ x = f x • u + g x • v

structure Channels (A : Matrix (Fin p) E ℚ) (B : Matrix (Fin t) E ℚ)
    (u v : Fin t → ℚ) (f g : Form E) : Prop where
  basis : LinearIndependent ℚ A.row
  unit : unitFull A
  connected : linked (dependencies A)
  tri : triangle (dependencies A) f g
  reach : complete (dependencies A) f g u v
  output : sends (dependencies A) B f g u v

def Family (A : Matrix (Fin p) E ℚ) (B : Matrix (Fin t) E ℚ) :=
  {S | ∃ I, basisAt A I ∧ S = Set.range (Schur.residual A B I).col}

structure Profile {ι : Type} (W : Set (Set (ι → ℚ))) (u v : ι → ℚ) : Prop where
  available : W.Nonempty
  subset : ∀ D ∈ W, ∀ x ∈ D, permits (Set.range (trio u v)) x
  each : ∀ i, ∃ D ∈ W, permits D (trio u v i)
  pair : ∀ D ∈ W, TwoOfThree D u v

def ResidualSubset : Prop :=
  ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
    Channels A B u v f g → ∀ D ∈ Family A B, ∀ x ∈ D, permits (Set.range (trio u v)) x

def ResidualEach : Prop :=
  ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
    Channels A B u v f g → ∀ i, ∃ D ∈ Family A B, permits D (trio u v i)

def ResidualPair : Prop :=
  ∀ {E : Type} [Fintype E] {p t : ℕ} {A : Matrix (Fin p) E ℚ}
    {B : Matrix (Fin t) E ℚ} {u v : Fin t → ℚ} {f g : Form E},
    Channels A B u v f g → ∀ D ∈ Family A B, TwoOfThree D u v

end GroupOptimization.GeneralDeltaIP.PortMinor
