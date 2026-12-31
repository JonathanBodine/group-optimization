import GeneralDeltaChallenges.DeviceClique
import GeneralDeltaChallenges.DeviceFeed
import GeneralDeltaChallenges.DeviceSteps
import GeneralDeltaChallenges.RationalWallLift

/-! # Excluding cliques through bounded edits and simultaneous devices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.DeviceClique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device Clique

variable {E M C I : Type} {U W : Space E} {R : Space I} {P : Set E}
    {r : C → Fin 3 → E} {J : Finset C} {e : Fin 3 → E} {q : I → E}

def Lacks [Fintype E] (p : ℕ) (U : Space E) :=
  ¬ HasMinor U (gradient p) ∧ ¬ HasMinor (dual U) (gradient p)

def Recover : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E)
    (q : I → E) (P : Set E) (R : Space I) (r : C → Fin 3 → E) (J : Finset C),
    Apart r J → Even U r J → Survivor U q P R → (∀ j ∈ J, Thin q (r j)) →
    Active R → HasMinor (U.comap (turn r J)) R

def Replacements : Prop :=
  ∀ s, 3 ≤ s → ∃ n, ∀ {E C : Type} [Fintype E] (U : Space E)
    (r : C → Fin 3 → E) (J : Finset C), Apart r J → Even U r J →
    Lacks s (U.comap (turn r J)) → Lacks n U

def Compress : Prop :=
  ∀ p, 3 ≤ p → ∃ n, ∀ {E M : Type} [Fintype E] [Fintype M]
    (U : Space E) (V : Space M), Lacks p U → Compression U V → Lacks n V

def Edit : Prop :=
  ∀ {E : Type} [Fintype E] (U W : Space E) (p b : ℕ),
    Lacks p U → distance U W ≤ b → Lacks ((2*b+1)*p) W

def GraphLimit : Prop :=
  ∀ p b, 3 ≤ p → ∃ n, ∀ {E F M : Type} [Fintype E] [Fintype F] [Fintype M]
    (U W : Space E) (R L : Space F) (Z : Space M),
    Lacks p U → distance U W ≤ b → HasMinor W R → Polarity R L → Compression L Z →
      Lacks n Z

end GroupOptimization.GeneralDeltaIP.DeviceClique
