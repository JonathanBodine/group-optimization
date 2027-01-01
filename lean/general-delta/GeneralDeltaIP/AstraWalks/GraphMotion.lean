import GeneralDeltaIP.AstraWalks.ResponseMotion
import GeneralDeltaIP.AstraWalks.Reorder

/-! # Variation of the three graph matrices after an arbitrary scalar extension -/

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

variable [Fintype I] [Fintype P] [Algebra ℂ K]

omit [Algebra ℂ K] in
theorem neutral (f : I → Dart V) (p : P → State V) (γ : Node I P → G) :
    transfer f p = (T f p γ 1)⁻¹.submatrix leaf id := by
  have e : twist (toll f p γ) (1 : AddChar G ℂ) (V := I ⊕ P) = fun _ ↦ 1 :=
    funext fun _ ↦ by simp [twist]
  rw [T,e]
  rfl

theorem extension_skew (φ : FieldOf f p →ₐ[ℂ] K) (χ : AddChar G ℂ) (γ : Node I P → G) :
    ((T f p γ χ)⁻¹.map φ)ᵀ = -((T f p γ χ)⁻¹.map φ) := by
  rw [← Matrix.transpose_map,skew_inverse (T f p γ χ) (generic_skew _ _) (unit_T _ _ _ _)]
  ext; simp

theorem graph_motion (γ : Node I P → G) (ψ : AddChar G ℂ) (g : P → ℂ)
    (φ : FieldOf f p →ₐ[ℂ] K) (d : Derivation ℂ K K) (a b a' b' : Node I P → K)
    (l : ((T f p γ 1).map φ).map d = wedge a b)
    (r : ((T f p γ ψ).map φ).map d = wedge a' b') :
    let M := (transfer f p).map φ
    let N := (paint f p γ ψ g).map φ
    Motion d M N ((discrepancy f p γ ψ g).map φ)
      (M *ᵥ a) (M *ᵥ b) (N *ᵥ a') (N *ᵥ b') := by
  intro M N
  let A := (T f p γ 1)⁻¹.map φ
  let B := (T f p γ ψ)⁻¹.map φ
  let w := fun i ↦ algebraMap ℂ K (g i)
  have a₀ : A.map d = wedge (A *ᵥ a) (A *ᵥ b) :=
    turn_inverse _ (unit_T f p γ 1) (generic_skew _ _) φ.toRingHom d a b l
  have b₀ : B.map d = wedge (B *ᵥ a') (B *ᵥ b') :=
    turn_inverse _ (unit_T f p γ ψ) (generic_skew _ _) φ.toRingHom d a' b' r
  have em : M = rowsAt 1 leaf A := by
    ext i j
    simp [M,neutral f p γ,A,rowsAt,rescale]
  have en : N = rowsAt w leaf B := by
    ext i j
    simp [N,paint,rowsAt,rescale,w,B]
  have ey : (discrepancy f p γ ψ g).map φ = responseDiff w leaf M N := by
    ext i j
    simp [discrepancy,responseDiff,w,M,N]
  rw [ey,em,en]
  exact response_motion w leaf A B (extension_skew φ 1 γ) (extension_skew φ ψ γ)
    d (fun i ↦ by simp [w]) a b a' b' a₀ b₀

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports