import GeneralDeltaChallenges.RationalWallOrientation

/-! # Lifting a graphic binary projection at cap one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.SignLift

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F I : Type} {a z : E → V} {L : Submodule ℚ (E → ℚ)}

def UnitLift : Prop :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)), rho L ≤ 1 →
    ∀ y ∈ modTwo L, ∃ x ∈ L, ∀ e, if y e = 0 then x e = 0 else x e = 1 ∨ x e = -1

def unitPair (a z : E → V) (W : (V → ℚ) →ₗ[ℚ] (E → ℚ)) :=
  ∀ e, ∃ α β : ℚ, (α = 1 ∨ α = -1) ∧ (β = 1 ∨ β = -1) ∧
    ∀ u, W u e = α * u (z e) - β * u (a e)

def Stars : Prop :=
  ∀ {E V : Type} [Fintype V] (a z : E → V) (L : Submodule ℚ (E → ℚ)),
    (∀ y ∈ tension (ZMod 2) a z, ∃ x ∈ L, ∀ e, if y e = 0 then x e = 0 else x e = 1 ∨ x e = -1) →
    ∃ W, unitPair a z W ∧ LinearMap.range W ≤ L

def FullSupport : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a z : E → V) (W : (V → ℚ) →ₗ[ℚ] (E → ℚ)),
    unitPair a z W → finrank ℚ (LinearMap.range W) ≤ finrank ℚ (tension ℚ a z) →
    ∃ u ∈ LinearMap.ker W, ∀ v, u v ≠ 0

def Graphic : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a z : E → V) (L : Submodule ℚ (E → ℚ)),
    rho L ≤ 1 → modTwo L = tension (ZMod 2) a z →
      ∃ s, L = (tension ℚ a z).map (RationalWall.turn s)

end GroupOptimization.GeneralDeltaIP.SignLift
