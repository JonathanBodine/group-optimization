import GeneralDeltaChallenges.AstraWalksWedges
import GeneralDeltaChallenges.AstraWalksDependent

/-! # Appendix I. The variation identity and its two-dimensional bases

The leaf weights can be arbitrary complex constants, in particular the
two reciprocal constants. The extension field is a complex algebra
equipped with a complex-algebra homomorphism from the rational functions.
-/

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

def rescale {A : Type} (g : P → K) (M : Matrix P A K) :=
  Matrix.of fun i j ↦ g i * M i j

def responseDiff {A : Type} (g : P → K) (l : P → A)
    (M N : Matrix P A K) := Matrix.of fun i j ↦ M i (l j) - N i (l j) * g j

variable [Fintype I] [Fintype P]

def paint (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) :=
  rescale (fun i ↦ algebraMap ℂ (FieldOf f p) (g i)) ((T f p γ ψ)⁻¹.submatrix leaf id)

def discrepancy (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) :=
  responseDiff (fun i ↦ algebraMap ℂ (FieldOf f p) (g i)) leaf
    (transfer f p) (paint f p γ ψ g)

def objFree (M : Matrix P (State J) K) (Y : Matrix P P K) (u : State J) :=
  Independent (space Y) (M.col u) (M.col (mate u))

def basisChange (M N : Matrix P (State J) K) (Y : Matrix P P K) (u : State J) (θ : Two K) :=
  fits (space Y) (M.col u) (M.col (mate u)) (N.col u) (N.col (mate u)) θ

def pairCols (M : Matrix P (State J) K) (u : State J) :=
  M.submatrix id ![u,mate u]

def Variation : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ),
    let M := transfer f p
    let N := paint f p γ ψ g
    let Y := discrepancy f p γ ψ g
    (∀ {K : Type} [Field K] [Algebra ℂ K] (φ : FieldOf f p →ₐ[ℂ] K) (d : Derivation ℂ K K)
      (a b a' b' : Node I P → K),
      ((T f p γ 1).map φ).map d = wedge a b → ((T f p γ ψ).map φ).map d = wedge a' b' →
        modulo (Y.map φ) (wedge (M.map φ *ᵥ a) (M.map φ *ᵥ b))
          (wedge (N.map φ *ᵥ a') (N.map φ *ᵥ b'))) ∧
    ∀ e : Link f p,
      let x := leftEnd (dirs f p) e
      let y := rightEnd (dirs f p) e
      modulo Y (wedge (M.col x) (M.col y))
        (algebraMap ℂ (FieldOf f p) (twist (toll f p γ) ψ e) • wedge (N.col x) (N.col y))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports