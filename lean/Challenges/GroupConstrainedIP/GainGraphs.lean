module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.GraphData

/-!
# Arc-indexed walks, gains and vertex-disjoint cycle packings
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GainGraphs

open scoped Classical

variable {V E G : Type*}

/-- Theorem 1.3 assigns a gain to each indexed arc, including loops and parallel arcs. -/
structure GainMultidigraph (V E G : Type*) extends ArcEndpoints V E where
  gain : E → G

/-- Directed walks in Section 7 include the cycles used in Theorem 1.3.
The empty walk stays at its start. Each next arc begins at the preceding head. -/
def Follows (D : GainMultidigraph V E G) : V → List E → V → Prop
  | u, [], v => u = v
  | u, e :: es, v => D.tail e = u ∧ Follows D (D.head e) es v

/-- A directed walk in Theorem 7.1 records each arc occurrence, including repeats.
A simple cycle in Theorem 1.3 imposes the additional conditions below. -/
structure Walk (D : GainMultidigraph V E G) where
  start : V
  finish : V
  arcs : List E
  follows : Follows D start arcs finish

variable {D : GainMultidigraph V E G}

/-- The visited vertices of a walk in Theorem 7.1, including both ends. -/
def Walk.verts (W : Walk D) : List V := W.start :: W.arcs.map D.head

/-- The gain γ(P) in Theorem 1.3 sums the labels along the walk P.
Each repeated occurrence of an arc contributes again. -/
def Walk.gain [AddCommGroup G] (W : Walk D) : G := (W.arcs.map D.gain).sum

/-- For Theorem 1.3 a nonempty closed walk with distinct tails is simple, including a single loop.
-/
structure SimpleCycle (D : GainMultidigraph V E G) extends Walk D where
  closed : finish = start
  nonempty : arcs ≠ []
  nodupVerts : (arcs.map D.tail).Nodup

/-- The vertices of one cycle in Theorem 1.3, counted once as tails. -/
def SimpleCycle.verts (C : SimpleCycle D) : Finset V := (C.arcs.map D.tail).toFinset

/-- The cycle gain of Theorem 1.3 sums the labels of its arcs. -/
def SimpleCycle.gain [AddCommGroup G] (C : SimpleCycle D) : G := C.toWalk.gain

/-- Theorem 1.3 permits any collection of pairwise vertex-disjoint simple directed cycles,
including the empty collection. -/
structure CyclePacking (D : GainMultidigraph V E G) where
  cycles : List (SimpleCycle D)
  disjoint : cycles.Pairwise fun C C' ↦ Disjoint C.verts C'.verts

/-- The packing gain in Theorem 1.3 is the sum of the cycle gains. -/
def CyclePacking.totalGain [AddCommGroup G] (P : CyclePacking D) : G :=
  (P.cycles.map SimpleCycle.gain).sum

/-- The set Σ(D) of all packing gains in Theorem 1.3. -/
def packingGains [AddCommGroup G] (D : GainMultidigraph V E G) : Set G :=
  {g | ∃ P : CyclePacking D, P.totalGain = g}

/-- Theorem 1.3 deletes X and precisely the arcs incident to X. -/
def GainMultidigraph.deleteVerts (D : GainMultidigraph V E G) (S : Finset V) :
    GainMultidigraph {u : V // u ∉ S} {e : E // D.tail e ∉ S ∧ D.head e ∉ S} G where
  tail e := ⟨D.tail e.val, e.property.1⟩
  head e := ⟨D.head e.val, e.property.2⟩
  gain e := D.gain e.val

/-- Walks in the remaining graph of Theorem 7.1 avoid all deleted vertices. -/
def Walk.Avoids (W : Walk D) (X : Finset V) : Prop := ∀ u ∈ W.verts, u ∉ X

/-- Section 7.1. Paths in Theorems 7.1 and 7.2 have no repeated vertices and may have
length zero. Keeping the arcs distinguishes gains on parallel arcs in Theorem 7.1. -/
structure ArcPath (D : GainMultidigraph V E G) extends Walk D where
  simple : toWalk.verts.Nodup

/-- The k paths of a linkage in Section 7.1 are vertex-disjoint, including their ends. -/
structure ArcLinkage (D : GainMultidigraph V E G) (k : ℕ) where
  path : Fin k → ArcPath D
  disjoint : Pairwise fun i j ↦ (path i).toWalk.verts.Disjoint (path j).toWalk.verts

/-- The path starts in Section 7.1, required to lie in A in Theorem 7.1. -/
def ArcLinkage.starts {k : ℕ} (U : ArcLinkage D k) : Finset V :=
  Finset.univ.image fun i ↦ (U.path i).start

/-- The path ends in Section 7.1, required to lie in B in Theorem 7.1. -/
def ArcLinkage.ends {k : ℕ} (U : ArcLinkage D k) : Finset V :=
  Finset.univ.image fun i ↦ (U.path i).finish

/-- Theorem 7.2 counts both endpoints among the vertices used by a linkage. -/
def ArcLinkage.UsesVertex {k : ℕ} (U : ArcLinkage D k) (x : V) : Prop :=
  ∃ i, x ∈ (U.path i).toWalk.verts

end GainGraphs

namespace Elementary

/-- Theorems 1.3 and 7.2 use elementary bounds. A fixed height h gives h iterations of x ↦ 2^x
starting at n + 2. -/
def tower : ℕ → ℕ → ℕ
  | 0, n => n + 2
  | h+1, n => 2 ^ tower h n

end Elementary

end GroupOptimization
