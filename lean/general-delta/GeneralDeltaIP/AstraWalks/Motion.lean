import GeneralDeltaChallenges.AstraWalksVariation
import GeneralDeltaIP.AstraWalks.Wedges
import GeneralDeltaIP.FlowEquality.Partial

/-! # Differentiating inverse matrices in an arbitrary extension -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
open Trails
variable {side : P → Bool} {O R : Finset (I ⊕ P)} {ω : ℂ} {X : Finset V}
  {q c b₀ : ℕ} {K : Type} [Field K]
open Module
variable {J U : Type} {g : P → ℂ} {ψ : AddChar G ℂ}
  {M N : Matrix P (State J) K} {Y : Matrix P P K} {θ : Two K} {u : State J}
  {a b a' b' : State J → K}

variable [Fintype P] [Algebra ℂ K] {d : Derivation ℂ K K}

structure Motion (d : Derivation ℂ K K) (M N : Matrix P U K) (Y : Matrix P P K)
    (x y z w : P → K) : Prop where
  skew : Yᵀ = -Y
  turn : Y.map d = wedge x y - wedge z w
  first : ∀ i, (M.map d).col i ∈ plane K x y
  second : ∀ i, (N.map d).col i ∈ plane K z w

theorem Motion.eq {M N : Matrix P U K} {x y z w : P → K}
    (h : Motion d M N Y x y z w) : modulo Y (wedge x y) (wedge z w) := by
  rw [modulo_iff h.skew,← h.turn]
  exact derive_project d _ h.skew

variable [Fintype U]

omit [Fintype P] [Algebra ℂ K] in
theorem sandwich (A : Matrix U U K) (sk : Aᵀ = -A) (x y : U → K) :
    -(A * wedge x y * A) = wedge (A *ᵥ x) (A *ᵥ y) := by
  have k (u : U → K) : u ᵥ* A = -(A *ᵥ u) := by rw [← mulVec_transpose,sk,neg_mulVec]
  rw [wedge,mul_sub,sub_mul,mul_vecMulVec,mul_vecMulVec,vecMulVec_mul,vecMulVec_mul,k,k]
  ext i j
  simp [wedge,vecMulVec_apply]
  ring

omit [Fintype P] in
theorem turn_inverse {F : Type} [Field F] [DecidableEq U]
    (A : Matrix U U F) (unit : IsUnit A.det) (sk : Aᵀ = -A)
    (φ : F →+* K) (d : Derivation ℂ K K) (x y : U → K)
    (m : (A.map φ).map d = wedge x y) :
    (A⁻¹.map φ).map d = wedge (A⁻¹.map φ *ᵥ x) (A⁻¹.map φ *ᵥ y) := by
  have u : IsUnit (A.map φ).det := by
    have e : φ A.det = (A.map φ).det := φ.map_det A
    rw [← e]; exact unit.map φ
  have s : (A⁻¹.map φ)ᵀ = -(A⁻¹.map φ) := by
    rw [← Matrix.transpose_map,skew_inverse A sk unit]
    ext
    simp
  have e : A⁻¹.map φ = (A.map φ)⁻¹ := by
    symm
    exact Matrix.inv_eq_right_inv (by rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ unit]; simp)
  rw [e,derive_inv d _ u,m,← e]
  exact sandwich _ s x y

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports