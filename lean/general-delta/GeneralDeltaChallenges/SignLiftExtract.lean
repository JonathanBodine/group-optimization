import GeneralDeltaChallenges.SignLift
import GeneralDeltaChallenges.RationalWallLabelled
import GeneralDeltaChallenges.CapPruneStable

/-! # Cap-one lifting on projected labels and recovery of a dual cone -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F I : Type} {a z : E → V} {L : Submodule ℚ (E → ℚ)}

open CapPrune Grid Wall BoxGrid Triangular

def Read : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (L : Submodule ℚ (E → ℚ)) (f : I → E),
    Injective f → rho (copies L f) ≤ rho L ∧
    distance (modTwo (copies L f)) (copies (modTwo L) f) ≤ Nat.log 2 (rho L)

def OnOne : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (r : ℕ),
    rho L ≤ 1 → WallOn (modTwo L) r → RationalWall.On L r

def Fork : Prop :=
  ∀ p r k : ℕ, ∃ n, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ 1 → ¬ HasMinor (dual (modTwo L)) (Clique.gradient p) →
    HasMinor (modTwo L) (Grid.gradient n) →
      WallOn (modTwo L) r ∨ HasMinor (dual (modTwo L)) (Prune.cone k)

def DualCone : Prop :=
  ∀ d m : ℕ, ∃ n : ℕ, ∀ {E I : Type} [Fintype E] [Fintype I]
    (L : Submodule ℚ (E → ℚ)) (f : I → E), Injective f → rho L ≤ d →
    HasMinor (dual (modTwo (copies L f))) (Prune.cone n) →
      HasMinor (modTwo (dual L)) (Prune.cone m)

def Cone : Prop :=
  ∀ d r : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ d → HasMinor (modTwo L) (Prune.cone n) → RationalWall.On L r

def Extract : Prop :=
  ∀ d p r : ℕ, ∃ n : ℕ, ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)),
    rho L ≤ d → ¬ HasMinor (dual (modTwo L)) (Clique.gradient p) →
    HasMinor (modTwo L) (Grid.gradient n) →
      RationalWall.On L r ∨ RationalWall.On (dual L) r

end GroupOptimization.GeneralDeltaIP.SignLift
