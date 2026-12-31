import GeneralDeltaChallenges.RationalWallLift
import GeneralDeltaChallenges.PatchworkCompatible
import GeneralDeltaChallenges.FlagReduction
import GeneralDeltaChallenges.FlagLipschitz

/-! # First localization on a rational wall projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RationalWall

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations PotentialTable TableRegion Subdivision Tracks Wall Perimeter PortCut

variable {F I H : Type} {r y n k a b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T : Relations.Rel F (Mark D)} {q : F → H} {B : Set (Site r)} {o : Site r}
    {x : I → ℕ}

open Replication PortCut Patchwork

variable {L : Submodule ℚ (F ⊕ Steps D → ℚ)} {d p : ℕ}

/-- The labels here are oriented in increasing coordinates along the original links. -/
def Exact (D : Link r → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) :=
  copies L Sum.inr = paths ℚ (lo r) (hi r) D

def Input [Fintype F] (d p : ℕ) (D : Link r → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) :=
  rho L ≤ d ∧ Exact D L ∧ ¬ HasMinor (modTwo L) (Clique.gradient p)

def FullSteps : Prop :=
  ∀ {F : Type} [Fintype F] (r d p : ℕ) (D : Link r → ℕ)
    (L : Submodule ℚ (F ⊕ Steps D → ℚ)), Input d p D L →
      ∃ U : Relations.Rel F (Steps D), modTwo L ≤ U ∧ distance (modTwo L) U ≤ Nat.log 2 d ∧
        U.map (marks F (Steps D)) = paths (ZMod 2) (lo r) (hi r) D ∧
        ¬ HasMinor U (Clique.gradient ((2 * Nat.log 2 d + 1)*p))

def Initial : Prop :=
  ∀ d p, ∃ k b r₀ : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ 10 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)), Input d p D L → Perimeter.Near D (modTwo L) k b

/-- The path input only needs the central half-squares specified in PathTest. -/
def Short : Prop :=
  ∀ d p b, 2 ≤ d → 5 ≤ p → ∃ h : ℕ,
    ∀ r, 10 ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F]
      (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (T : Relations.Rel F (Mark D)),
      Input d p D L → Faithful T → EvenMarks T →
      distance (modTwo L) (wallSpace D T) ≤ b → PathTest D T h

def Flags : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (X : Space E) (d b : ℕ),
    rho L ≤ d → distance (modTwo L) X ≤ b → Flag.nonregularity X ≤ 2*d + 2*b

end GroupOptimization.GeneralDeltaIP.RationalWall
