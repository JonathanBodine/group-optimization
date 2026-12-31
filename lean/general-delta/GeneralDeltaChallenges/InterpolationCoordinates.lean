import GeneralDeltaChallenges.InterpolationParity
import GeneralDeltaChallenges.RepairDisk

/-! # The two boundary relations of a linear system -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

/-- The transpose acts on a row of gap coefficients, returning
the coefficients of the potentials in the same functional. -/
def transposes [Fintype M] (d δ : Bits M →ₗ[ZMod 2] Bits M) :=
  ∀ x y, δ x ⬝ᵥ y = x ⬝ᵥ d y

def fullEven [Fintype M] (d : Bits M →ₗ[ZMod 2] Bits M) :=
  ∀ y, y ∈ LinearMap.range d ↔ (∑ i, y i) = 0

def Coordinates [Fintype E] [Fintype M] (Q : Relations.Rel E M)
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M) :=
  fullEven d ∧ transposes d δ ∧ dual Q = display W (δ.comp H)

def TransposeRank : Prop :=
  ∀ {M : Type} [Fintype M] (d δ : Bits M →ₗ[ZMod 2] Bits M),
    fullEven d → transposes d δ → finrank (ZMod 2) (LinearMap.ker δ) ≤ 1

def CyclicTranspose : Prop :=
  ∀ n, fullEven (cyclic n) ∧ ∃ δ, transposes (cyclic n) δ

def ChartTable : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M]
    (W : Space E) (Y : Bits E →ₗ[ZMod 2] Bits M) (k : ℕ),
    tableCost (display W Y) k ↔ ∀ D, chart W D → low W Y D k

def GapPins : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
    (W : Space E) (H : Bits E →ₗ[ZMod 2] Bits M) (d δ : Bits M →ₗ[ZMod 2] Bits M),
    Coordinates Q W H d δ →
    ∀ S, attainable (gaps Q d) S = parity ((center W Sᶜ).map H)

def PutCoordinates : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (Q : Relations.Rel E M)
    (d δ : Bits M →ₗ[ZMod 2] Bits M), fullEven d → transposes d δ →
    constantsOnly d → translation Q → freeInput Q →
    ∃ (H : Bits E →ₗ[ZMod 2] Bits M), Coordinates Q (domain (dual Q)) H d δ

end GroupOptimization.GeneralDeltaIP.Interpolation
