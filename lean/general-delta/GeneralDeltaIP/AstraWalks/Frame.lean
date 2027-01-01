import GeneralDeltaIP.AstraWalks.Motion

/-! # Restricting a motion to scaled rows and columns -/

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

variable [Fintype U] [Algebra ℂ K]

def rowsAt (g : P → K) (l : P → U) (A : Matrix U U K) :=
  rescale g (A.submatrix l id)

omit [Algebra ℂ K] in
theorem rowsAt_apply (g : P → K) (l : P → U) (A : Matrix U U K) (a : U → K) (i : P) :
    (rowsAt g l A *ᵥ a) i = g i * (A *ᵥ a) (l i) := by
  simp [rowsAt,rescale,mulVec,dotProduct,Finset.mul_sum,mul_assoc]

theorem frame (g : P → K) (l : P → U) (A : Matrix U U K)
    (d : Derivation ℂ K K) (a b : U → K) (zero : ∀ i, d (g i) = 0)
    (turn : A.map d = wedge (A *ᵥ a) (A *ᵥ b)) :
    let M := rowsAt g l A
    (∀ i j, d (M i (l j) * g j) = wedge (M *ᵥ a) (M *ᵥ b) i j) ∧
      ∀ i, (M.map d).col i ∈ plane K (M *ᵥ a) (M *ᵥ b) := by
  intro M
  have entry (i j) : d (M i j) =
      (M *ᵥ a) i * (A *ᵥ b) j - (M *ᵥ b) i * (A *ᵥ a) j := by
    have e : d (A (l i) j) = wedge (A *ᵥ a) (A *ᵥ b) (l i) j :=
      congrArg (fun N ↦ N (l i) j) turn
    dsimp [M]
    rw [rowsAt_apply,rowsAt_apply]
    simp [rowsAt,rescale,Derivation.leibniz,zero,e,wedge,vecMulVec_apply]
    ring
  constructor
  · intro i j
    rw [Derivation.leibniz,zero,entry,smul_zero,zero_add,smul_eq_mul]
    unfold M
    rw [wedge,Matrix.sub_apply,vecMulVec_apply,vecMulVec_apply,rowsAt_apply _ _ _ _ j,
      rowsAt_apply _ _ _ _ j]
    ring
  intro j
  refine plane_mem.mpr ⟨(A *ᵥ b) j,-(A *ᵥ a) j,?_⟩
  ext i
  simp [entry]
  ring

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports