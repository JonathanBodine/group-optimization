import GeneralDeltaChallenges.AstraWalksLinks
import GeneralDeltaChallenges.FlowEqualityLink

/-! # Appendix I. Object-disjoint paths imply rank with physical packing loss -/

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
variable {S T₀ : Finset (Node I P)}

def disjointPaths (f : I → Dart V) (p : P → State V)
    (X Y : Finset (Node I P)) (t : ℕ) :=
  let D := walkGraph f p
  ∃ Q : Fin t → DirPath D, (∀ i, joins D X Y (Q i)) ∧
    Pairwise fun i j ↦ ∀ x, Sum.inl x ∈ (Q i).verts → Sum.inl x ∉ (Q j).verts

def PathRank : Prop :=
  ∀ {V I P G U W : Type} [Fintype I] [Fintype P] [AddCommGroup G] [Fintype U] [Fintype W]
    (f : I → Dart V) (p : P → State V) (γ : Node I P → G) (χ : AddChar G ℂ)
    (s : U → Node I P) (t : W → Node I P) (q n : ℕ), FewCycles f q →
    disjointPaths f p (univ.image s) (univ.image t) n →
    n ≤ ((T f p γ χ)⁻¹.submatrix (mate ∘ s) t).rank + q

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports