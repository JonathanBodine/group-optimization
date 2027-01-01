import GeneralDeltaChallenges.Paper3Boundary

/-! # The vertex relation and cyclic gap coordinates (D.51) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Matrix Binary Relations Block PairRepair Interpolation CyclicTest
open scoped Classical

variable {E M L : Type} [Fintype E] [Fintype M] [Fintype L]
  {Q : Relations.Rel E M} {R : Matrix L E (ZMod 2)} {N : Matrix L M (ZMod 2)}
  {Y : Bits E →ₗ[ZMod 2] Bits M}

def physicalKernel (Q : Relations.Rel E M) (R : Matrix L E (ZMod 2)) :=
  ∀ w, Sum.elim w (0 : Bits M) ∈ Q ↔ R *ᵥ w = 0

def presents (Q : Relations.Rel E M) (R : Matrix L E (ZMod 2))
    (N : Matrix L M (ZMod 2)) :=
  ∀ w a, Sum.elim w a ∈ Q ↔ R *ᵥ w = N *ᵥ a

/-- The column bases use restriction to I on the row space, and v is
the corresponding table of identity rows. On I the rows Y(vᵢ) are thus
precisely those of the solved matrix R_I⁻¹ N. -/
def vertexCoordinates (Q : Relations.Rel E M) (R : Matrix L E (ZMod 2))
    (N : Matrix L M (ZMod 2)) (Y : Bits E →ₗ[ZMod 2] Bits M) :=
  Y.comp R.vecMulLinear = N.vecMulLinear ∧
  (∀ y v, Sum.elim y v ∈ dual Q ↔ ∃ z, y = z ᵥ* R ∧ v = z ᵥ* N) ∧
  dual Q = display (LinearMap.range R.vecMulLinear) Y ∧ EvenMarks (dual Q) ∧
  (∀ I v, IdentityRows (LinearMap.range R.vecMulLinear) I v →
    ∀ w, (∀ i ∉ I, w i = 0) → ∀ a, Sum.elim w a ∈ Q ↔
      ∀ i ∈ I, w i = Y (v i) ⬝ᵥ a) ∧
  ∀ c, (∀ I, chart (LinearMap.range R.vecMulLinear) I →
    low (LinearMap.range R.vecMulLinear) Y I c) → repair (dual Q) (repairCost (3*c))

def cyclicFactor {n : ℕ} (Q : Relations.Rel E (Fin (n+1))) (R : Matrix L E (ZMod 2))
    (N : Matrix L (Fin (n+1)) (ZMod 2)) (Y : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))) :=
  ∃ (H : Matrix L (Fin (n+1)) (ZMod 2)) (U : Bits E →ₗ[ZMod 2] Bits (Fin (n+1))),
    N = H * LinearMap.toMatrix' (cyclic n) ∧
    (∀ w a, Sum.elim w a ∈ Q ↔ R *ᵥ w = H *ᵥ cyclic n a) ∧
    U.comp R.vecMulLinear = H.vecMulLinear ∧
    Coordinates Q (LinearMap.range R.vecMulLinear) U (cyclic n) (derivative n) ∧
    ∀ I v, IdentityRows (LinearMap.range R.vecMulLinear) I v →
      ∀ i ∈ I, Y (v i) = derivative n (U (v i))

def FreeCoordinates : Prop :=
  (∀ {E M L : Type} [Fintype E] [Fintype M] [Fintype L] (Q : Relations.Rel E M)
    (R : Matrix L E (ZMod 2)), freeInput Q → translation Q →
    LinearIndependent (ZMod 2) R.row → physicalKernel Q R →
      (∃! N, presents Q R N) ∧
      ∀ N, presents Q R N → N *ᵥ 1 = 0 ∧ ∃ Y, vertexCoordinates Q R N Y) ∧
  ∀ {E L : Type} [Fintype E] [Fintype L] {n : ℕ}
    (Q : Relations.Rel E (Fin (n+1))) (R : Matrix L E (ZMod 2)) N Y,
    freeInput Q → translation Q → presents Q R N → vertexCoordinates Q R N Y →
    cyclicFactor Q R N Y

end GroupOptimization.GeneralDeltaIP.Astra.Disk
