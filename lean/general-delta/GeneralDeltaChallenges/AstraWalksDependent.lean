import GeneralDeltaChallenges.AstraWalksDifference
import GeneralDeltaChallenges.FlowEqualityPlane

/-! # Appendix I. Cutting dependent links -/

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

def linkLimit (ξ q : ℕ) := 4*(ξ+q)^2 + 8*(ξ+q) + 2 + 7*q

def turnsAt (L : List (Node I P)) (e : Transition f p) :=
  [e.val.1,mate e.val.2] <:+: L ∨ [e.val.2,mate e.val.1] <:+: L

variable [Fintype I] [Fintype P]

def transfer (f : I → Dart V) (p : P → State V) :=
  (generic (dirs f p) (fun _ ↦ 1))⁻¹.submatrix leaf id

def sound (f : I → Dart V) (p : P → State V)
    (Ξ : Submodule (FieldOf f p) (P → FieldOf f p)) (e : Link f p) :=
  Independent Ξ ((transfer f p).col (leftEnd (dirs f p) e))
    ((transfer f p).col (rightEnd (dirs f p) e))

def Dependent : Prop :=
  ∀ {V I P : Type} [Fintype V] [Fintype I] [Fintype P]
    (f : I → Dart V) (p : P → State V) (q ξ : ℕ), FewCycles f q →
    ∀ Ξ : Submodule (FieldOf f p) (P → FieldOf f p),
      Module.finrank (FieldOf f p) Ξ ≤ ξ →
    (∃ O : Finset (I ⊕ P), O.card ≤ linkLimit ξ q ∧
      ∀ i j L, portWalk f p i j L → (∀ x ∈ L, x.1 ∉ O) →
        ∀ x ∈ L, sound f p Ξ (.inr x.1)) ∧
    (∃ (O : Finset (I ⊕ P)) (X : Finset V), O.card ≤ linkLimit ξ q ∧ X.card ≤ 7*q ∧
      ∀ i j L, portWalk f p i j L → (∀ x ∈ L, x.1 ∉ O ∧ ¬ through f p X x.1) →
        ∀ e : Transition f p, turnsAt L e → sound f p Ξ (.inl e))

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports