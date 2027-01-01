import GeneralDeltaChallenges.AstraDiskRooms

/-! # The apex alternative before the inside contractions -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Scenery WallGraph
open scoped Classical

namespace Levels

variable {E V K : Type} {n : ℕ}

/-- O consists of ordinary outside vertices. Extend the level function by
3(n+1) to the apex and inside-only vertices. The shared ordinary vertices
are precisely the top slice of O. -/
structure Outside (G : Scene E V) (S : Set E) (O : Set V)
    (f : V → ℕ) (o : V) (n : ℕ) : Prop where
  edges : S ⊆ G.graph
  apex : o ∉ O
  levels : ∀ x ∉ O, f x = 3*(n+1)
  readings : G.rim ⊆ insert o (Terrace.slice O f 0)
  low : ∀ e ∈ G.graph \ S, G.a e ∈ insert o O ∧ G.b e ∈ insert o O
  step : ∀ e ∈ G.graph \ S, G.a e ≠ o → G.b e ≠ o → Terrace.Step f (G.a e) (G.b e)
  rows : Terrace.Rows G.a G.b (G.graph \ S) O f (3*(n+1))
  high : ∀ e ∈ S, f (G.a e) = 3*(n+1) ∧ f (G.b e) = 3*(n+1)

/-- π contracts connected inside fibers, keeping the outside vertices
distinct. The selected edges can be any subset of the remaining edges.
P i is a connected path support up to but excluding the last vertex.
The edge from P i to the top vertex restores that final step. -/
structure Contracted (G : Scene E V) (S : Set E) (O : Set V)
    (f : V → ℕ) (o : V) (π : V → K) (g : Option (Grid.Vertex n) → K)
    (P : Fin (n+1) → Set K) : Prop where
  fibers : ∀ z, Tied G.a G.b S (π ⁻¹' {z})
  outside : InjOn π (insert o O)
  grid : Injective g
  live : ∀ j, g j ∈ range π
  apex : π o = g none
  off : Disjoint (π '' O) (range g)
  join : ∀ e : Cylinder.Fan n, Adj (π ∘ G.a) (π ∘ G.b) S
    (g (Cylinder.src e)) (g (Cylinder.dst e))
  paths : Pairwise fun i j ↦ Disjoint (P i) (P j)
  ordinary : ∀ i, Disjoint (P i) (range g)
  start : ∀ i, ∃ x ∈ O, f x = 2*(n+1) ∧ π x ∈ P i
  tied : ∀ i, Tied (π ∘ G.a) (π ∘ G.b) G.graph (P i)
  upper : ∀ i x, π x ∈ P i → 2*(n+1) ≤ f x
  last : ∀ i, ∃ z ∈ P i, Adj (π ∘ G.a) (π ∘ G.b) G.graph z (g (Terrace.top i))

def Apex {E : Type} (m : ℕ) (W : Relations.Space E) (S : Set E) :=
  ∃ (n : ℕ) (V K : Type) (_ : Fintype V) (G : Scene E V) (O : Set V) (f : V → ℕ)
    (o : V) (π : V → K) (g : Option (Grid.Vertex n) → K) (P : Fin (n+1) → Set K),
    m = n+1 ∧ W = total G ∧ Outside G S O f o n ∧ Contracted G S O f o π g P

end Levels

open Binary

def EmbeddedConfigurations : Prop :=
  ∀ k : ℕ, ∃ n₀ b : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ {E : Type} [Fintype E]
    (W : Relations.Space E) (S : Set E), Flag.nonregularity W ≤ k →
    (Rings.EmbeddedDeep n W S →
      ∃ Z, Pair.Join Z S ∧ (distance (dual W) Z ≤ b ∨ distance W Z ≤ b)) ∧
    (Levels.Apex n W S → ∃ Z, Pair.Join Z S ∧ distance (dual W) Z ≤ b)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
