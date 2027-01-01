import GeneralDeltaChallenges.AstraWalksSpecial
import GeneralDeltaChallenges.AstraWalksTests

/-! # Appendix I. The bounded-rank difference and its stabilization

As in I.9 all calculations after deletions take place over the original
rational-function field. Padded leaf matrices have zero rows and columns
on the deleted ports. An object deletion O contains all objects incident
to the vertex deletion X. A walk survives precisely if each of its
objects survives.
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

def ratio (ω : ℂ) (d : Bool) := if d then ω else ω⁻¹

def balanced {n : ℕ} (side : P → Bool) (u v : Fin n → P) :=
  ∑ k, ((side (u k)).toNat + (side (v k)).toNat) = n

def keeps (f : I → Dart V) (p : P → State V) (side : P → Bool)
    (X : Finset V) (O : Finset (I ⊕ P)) :=
  (∀ o, through f p X o → o ∈ O) ∧
  ∀ (Y : Finset V) {n : ℕ} (u v : Fin n → P) (Q : Fin n → List (Node I P)),
    balanced side u v → (∀ k, portWalk f p (u k) (v k) (Q k)) →
    (∀ k, ∀ x ∈ Q k, ¬ through f p (X ∪ Y) x.1) →
    ∀ k, ∀ x ∈ Q k, x.1 ∉ O ∧ ¬ through f p Y x.1

variable [Fintype I] [Fintype P]

def padded (f : I → Dart V) (p : P → State V) (γ : Node I P → G)
    (χ : AddChar G ℂ) (O : Finset (I ⊕ P)) :=
  (generic (dirs f p) (trim (dirs f p) O (twist (toll f p γ) χ)))⁻¹.submatrix leaf leaf

def normalized (side : P → Bool) (s : Bool → K) (A B : Matrix P P K) :=
  Matrix.of fun i j ↦ A i j - s (side i) * B i j * s (side j)

def delta (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (side : P → Bool)
    (ψ : AddChar G ℂ) (ω : ℂ) (O : Finset (I ⊕ P)) :=
  normalized side (fun d ↦ algebraMap ℂ (FieldOf f p) (ratio ω d))
    (padded f p γ 1 O) (padded f p γ ψ O)

def Difference : Prop :=
  ∀ {V I P G : Type} [Fintype V] [Fintype I] [Fintype P] [AddCommGroup G] [Fintype G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (side : P → Bool)
    (q : ℕ) (ρ : G), (∀ i, γ (leaf i) = 0) → FewCycles f q → missing f p γ side ρ →
    let c := 4 * (Fintype.card G)^2
    ∃ (X : Finset V) (O : Finset (I ⊕ P)) (ψ : AddChar G ℂ) (ω : ℂ),
      X.card ≤ 10*c+10+q ∧ keeps f p side X O ∧ ψ ≠ 1 ∧ ω ≠ 0 ∧
      (delta f p γ side ψ ω O).rank ≤ 4*c

def Stabilize : Prop :=
  ∀ {V I P G : Type} [Fintype I] [Fintype P] [AddCommGroup G]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (side : P → Bool)
    (ψ : AddChar G ℂ) (ω : ℂ) (O : Finset (I ⊕ P)) (c b₀ : ℕ),
    let r := fun X ↦ (delta f p γ side ψ ω X).rank
    r O ≤ 4*c → ∃ B : Finset (I ⊕ P), Disjoint O B ∧ B.card ≤ 4*c*b₀ ∧
      ∀ R : Finset (I ⊕ P), R.card ≤ b₀ → r (O ∪ B ∪ R) = r (O ∪ B)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports