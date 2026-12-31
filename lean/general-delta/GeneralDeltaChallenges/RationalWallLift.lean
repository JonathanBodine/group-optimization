import GeneralDeltaChallenges.GridRobust
import GeneralDeltaChallenges.PerimeterLocal

/-! # Completing a binary projection while preserving clique exclusion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {F V E I : Type} {a z : I → V} {d b p r : ℕ} {U X : Space E}

def CopiesOfClique : Prop :=
  ∀ p r : ℕ, HasMinor (Clique.gradient (r*p)) (Grid.repeated (Clique.gradient p) r)

def NearClique : Prop :=
  ∀ {E : Type} [Fintype E] (U X : Space E) (p b : ℕ),
    distance U X ≤ b → HasMinor U (Clique.gradient ((2*b+1)*p)) →
      HasMinor X (Clique.gradient p)

def TensionReduction : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (a z : I → V),
    modTwo (tension ℚ a z) = tension (ZMod 2) a z

def ProjectionLoss : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (L : Submodule ℚ (E → ℚ)) (f : I → E),
    Injective f → copies (modTwo L) f ≤ modTwo (copies L f) ∧
      distance (copies (modTwo L) f) (modTwo (copies L f)) ≤ Nat.log 2 (rho L)

def Complete : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E) (f : I → E) (Y : Space I),
    Injective f → copies U f ≤ Y →
      ∃ X : Space E, U ≤ X ∧ copies X f = Y ∧ distance U X = distance (copies U f) Y

end GroupOptimization.GeneralDeltaIP.RationalWall
