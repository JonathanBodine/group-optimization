import GeneralDeltaChallenges.DeviceClip

/-! # A large pair join and the two compression steps -/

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

def localCuts [Fintype E] (U : Space E) (g : ℕ → ℕ) :=
  OnCuts (fun V b ↦ Near V b) U g

def Polarity [Fintype E] (U W : Space E) := W = U ∨ W = dual U

def WideJoin [Fintype E] (U : Space E) (h b : ℕ) :=
  ∃ (W J : Space E) (S : Set E), Polarity U W ∧ distance W J ≤ h ∧ Pair.Join J S ∧
    ¬ Near (project U S) b ∧ ¬ Near (project U Sᶜ) b

def LargeJoin : Prop :=
  ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a : ℕ,
    ∀ {E : Type} [Fintype E] (U : Space E), nonregularity U ≤ k → localCuts U g →
      WideJoin U h (g (2+2*h)) → regularDistance U ≤ a

def moved (g : ℕ → ℕ) (h w : ℕ) := g (w+2*h) + (w+2*h) + h

def RankEdit : Prop :=
  ∀ {E : Type} [Fintype E] (U W V : Space E) (g : ℕ → ℕ) (h : ℕ),
    Monotone g → OnCuts (@Tight) U g → Polarity U W → distance W V ≤ h →
      OnCuts (@Tight) V (moved g h)

def SizeEdit : Prop :=
  ∀ {E : Type} [Fintype E] (U W V : Space E) (g : ℕ → ℕ) (h : ℕ),
    Monotone g → Minimum.Controlled U g → Polarity U W → distance W V ≤ h →
      Minimum.Controlled V (moved g h)

end GroupOptimization.GeneralDeltaIP.Device
