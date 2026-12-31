import GeneralDeltaChallenges.DeviceLarge

/-! # Two successive compressions before a pair join -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}
    {I : Type} {l : I → E} {u : Bits I →ₗ[ZMod 2] Bits I}

def ShortOutside : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → ∀ c b,
      (finrank (ZMod 2) (project U (t ⁻¹' {c})ᶜ) ≤ b →
        finrank (ZMod 2) (U.map f) ≤ b+3) ∧
      (Tight (project U (t ⁻¹' {c})ᶜ) b → Near (U.map f) (b+3))

/-- One choice of polarity, one edit of bounded distance, then any
simultaneous family of blocks in the split form. -/
def Step [Fintype E] (U : Space E) (V : Space M) (h : ℕ) :=
  ∃ (C : Type) (_ : Fintype C) (t : E → C) (s : M → C) (Y W Z : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f ∧ Polarity U W ∧ distance W Z ≤ h ∧ Realizes Y f Z ∧ Z.map f = V

def budget (g : ℕ → ℕ) (h w : ℕ) := moved g h w + w

def First : Prop :=
  ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g →
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      nonregularity U ≤ k → Minimum.Controlled U g → Step U V h →
      nonregularity V ≤ k+2*h ∧ OnCuts (@Tight) V (budget g h)

def Second : Prop :=
  ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g →
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      nonregularity U ≤ k → OnCuts (@Tight) U g → Step U V h →
      nonregularity V ≤ k+2*h ∧ localCuts V (budget g h)

def UndoFirst : Prop :=
  ∀ (k h a : ℕ) (g : ℕ → ℕ), Monotone g → ∃ b : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      nonregularity U ≤ k → Minimum.Controlled U g → Step U V h →
      ¬ Tight V (moved g h 2 + 3) → regularDistance V ≤ a → regularDistance U ≤ b

def UndoSecond : Prop :=
  ∀ (k h a : ℕ) (g : ℕ → ℕ), Monotone g → ∃ b : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      nonregularity U ≤ k → OnCuts (@Tight) U g → Step U V h →
      ¬ Near V (moved g h 2 + 3) → regularDistance V ≤ a → regularDistance U ≤ b

def TwoSteps : Prop :=
  ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a b : ℕ,
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (W : Space I),
      nonregularity U ≤ k → Minimum.Controlled U g → Step U V h → Step V W h →
      WideJoin W h b → regularDistance U ≤ a

end GroupOptimization.GeneralDeltaIP.Device
