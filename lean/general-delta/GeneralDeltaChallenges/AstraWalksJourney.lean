import GeneralDeltaChallenges.AstraWalksMosaic

/-! # Exterior walks with any multiplicity of original labelled edges -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}


inductive Journey [AddCommGroup G] (f : I → Dart V) (γ : I → G) (S : Set I) (A : Set V) :
    State V → State V → G → Prop
  | here (x : State V) : x.1 ∈ A → Journey f γ S A x x 0
  | move {x y z g i} : Journey f γ S A x y g → i ∈ S → (f i).Goes y z → z.1 ∈ A →
      Journey f γ S A x z (g+γ i)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
