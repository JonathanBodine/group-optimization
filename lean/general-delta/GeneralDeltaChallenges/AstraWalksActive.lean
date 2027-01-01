import GeneralDeltaChallenges.AstraWalksTheta

/-! # Appendix I. Vertex support and mixed objects -/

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
open Rational
variable {δ : Diff (Link f p) ℂ} {v : V} {e : Transition f p}
  {t : Two (FieldOf f p)} {o : Node I P}

def offDiagonal (θ : Two K) := θ 0 1 ≠ 0 ∨ θ 1 0 ≠ 0

def atSite (e : Transition f p) (v : V) :=
  spot f p e.val.1 = some (v,true) ∧ spot f p e.val.2 = some (v,false)

def localSpace [Fintype P] (M : Matrix P (State J) K) (Y : Matrix P P K) (u : State J) :=
  space Y ⊔ plane K (M.col u) (M.col (mate u))

variable [Fintype V] [Fintype I] [Fintype P]

def vertexSet (δ : Diff (Link f p) ℂ) (t : Two (FieldOf f p)) :=
  univ.filter fun v ↦ ∃ e : Transition f p, atSite e v ∧ t.map (δ (.inl e)) ≠ 0

/-- Either node can be used to index its object. Joint independence
excludes repetitions or including both nodes of an object. -/
def VertexSets : Prop :=
  ∀ {V I P G : Type} [Fintype V] [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) (δ : Diff (Link f p) ℂ), Partial δ →
    let M := transfer f p
    let N := paint f p γ ψ g
    let Y := discrepancy f p γ ψ g
    (∀ (A : Finset (Node I P)) (θ : Node I P → Two (FieldOf f p)),
      Joint (space Y) M A → (∀ u ∈ A, basisChange M N Y u (θ u)) →
      ∀ v, (A.filter fun u ↦ v ∈ vertexSet δ (θ u)).card ≤ 4) ∧
    ∀ u θ, objFree M Y u → basisChange M N Y u θ →
      (∀ v ∈ vertexSet δ θ, ∀ e : Transition f p, atSite e v →
        ¬ Independent (localSpace M Y u) (M.col e.val.1) (M.col e.val.2)) ∧
      (offDiagonal θ → ∃ C, OddCycle f C ∧ ∀ e ∈ C, Inside f (vertexSet δ θ) e.1)

def FewMixed : Prop :=
  ∀ {V I P G : Type} [Fintype V] [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (ψ : AddChar G ℂ) (g : P → ℂ) (q c : ℕ), FewCycles f q →
    let M := transfer f p
    let N := paint f p γ ψ g
    let Y := discrepancy f p γ ψ g
    let b₀ := linkLimit (4*c+2) q
    Y.rank ≤ 4*c →
    ∀ (A : Finset (Node I P)) (θ : Node I P → Two (FieldOf f p)),
      Joint (space Y) M A → (∀ u ∈ A, basisChange M N Y u (θ u) ∧ offDiagonal (θ u)) →
      A.card ≤ q * (21*b₀+1)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports