import GeneralDeltaIP.AstraWalks.PulseTest
import GeneralDeltaIP.AstraWalks.VertexGauge

/-! # Vertex sets of varying object representations -/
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

theorem vertexSets : VertexSets := by
  intro V I P G _ _ _ _ f p γ ψ g δ hd M N Y
  exact ⟨fun _ _ h k ↦ vertex_count hd h k, fun _ _ h k ↦
    ⟨fun _ m _ a ↦ vertex_bad hd h k m a,active_cycle hd h k⟩⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
