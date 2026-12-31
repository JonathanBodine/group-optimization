import GeneralDeltaChallenges.DeviceSteps
import GeneralDeltaChallenges.Width

/-! # The branch-width test for the final join -/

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

def ProductWidth : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (b : ℕ), Near U b → branchWidth U ≤ 6*b + 9

def WidthJoin [Fintype E] (U : Space E) (h b : ℕ) :=
  ∃ (W J : Space E) (S : Set E), Polarity U W ∧ distance W J ≤ h ∧ Pair.Join J S ∧
    b < branchWidth (project U S) ∧ b < branchWidth (project U Sᶜ)

def TwoCompressions : Prop :=
  ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a b : ℕ,
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (W : Space I),
      nonregularity U ≤ k → Minimum.Controlled U g → Step U V h → Step V W h →
      WidthJoin W h b → regularDistance U ≤ a

end GroupOptimization.GeneralDeltaIP.Device
