import GeneralDeltaChallenges.DeviceWidth
import GeneralDeltaChallenges.DeviceFeed

/-! # Rank and width bounds, and the option of stopping after one round -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

def FirstRank : Prop :=
  ∀ h (g : ℕ → ℕ), Monotone g →
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      Minimum.Controlled U g → Step U V h → ∀ S : Set M,
      min (finrank (ZMod 2) (project V S)) (finrank (ZMod 2) (project V Sᶜ)) ≤
        budget g h (cutOrder V S)

def SecondWidth : Prop :=
  ∀ h (g : ℕ → ℕ), Monotone g →
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (W : Space I),
      Minimum.Controlled U g → Step U V h → Step V W h → ∀ S : Set I,
      min (branchWidth (project W S)) (branchWidth (project W Sᶜ)) ≤
        6 * budget (budget g h) h (cutOrder W S) + 9

def OneCompression : Prop :=
  ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a b : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (V : Space M),
      nonregularity U ≤ k → Minimum.Controlled U g → Step U V h →
      WidthJoin V h b → regularDistance U ≤ a

end GroupOptimization.GeneralDeltaIP.Device
