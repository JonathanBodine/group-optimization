module

public import Challenges.DeltaModularIP.SignedGraphs
public import Challenges.GroupConstrainedIP.Lemmas.LinkageData

/-!
# Intersecting brambles and wall subdivisions with indexed arcs
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.SignedCycles

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical

variable {V E I G : Type} {n m r v : ℕ}

/-- Section 13.1. A power tower of height h above x. -/
def tow (h x : ℕ) := (fun a : ℕ ↦ 2 ^ a)^[h] x

/-- Theorem 13.1 (Directed grid theorem for intersecting brambles). Intersecting strongly
connected vertex sets of order at least b. -/
def Bramble [DecidableEq V] (Γ : GainMultidigraph V E Unit) (ℬ : Finset (Finset V)) (b : ℕ) :=
  BrambleWall.IsIntersectingBramble Γ ℬ ∧ BrambleWall.HittingNumberGe ℬ b

/-- Appendix H, Theorem 13.1 (Directed grid theorem for intersecting brambles). At a grid point
the false end receives and the true end sends. The two ends coincide on the first and last rings.
-/
abbrev WallEnd (r : ℕ) := Fin r × Fin (2 * r) × Bool

/-- Theorem 13.1 (Directed grid theorem for intersecting brambles). Ring arcs, alternating spokes
and the splitting arc at every interior grid point, in that order. -/
def WallArc (x y : WallEnd r) : Prop :=
  (x.2.2 = true ∧ y.2.2 = false ∧
    ((x.1 = y.1 ∧ y.2.1 = SignedGraph.next x.2.1) ∨
      (x.2.1 = y.2.1 ∧ if Even x.2.1.val then y.1.val = x.1.val + 1
        else x.1.val = y.1.val + 1))) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = false ∧ y.2.2 = true ∧
    0 < x.1.val ∧ x.1.val + 1 < r)

/-- Theorem 13.1 (Directed grid theorem for intersecting brambles). Ordered pairs representing the
arcs of the wall. -/
abbrev WallEdges (r : ℕ) := {e : WallEnd r × WallEnd r // WallArc e.1 e.2}

/-- Theorem 13.1 (Directed grid theorem for intersecting brambles). Replace each arc by a nonempty
path. A shared vertex of distinct paths must be a wall vertex, and these occur only as endpoints.
-/
structure WallSubdivision (Γ : GainMultidigraph V E Unit) (r : ℕ) where
  vertex : WallEnd r → V
  distinct : ∀ x y, vertex x = vertex y ↔ x.1 = y.1 ∧ x.2.1 = y.2.1 ∧
    (x.2.2 = y.2.2 ∨ x.1.val = 0 ∨ x.1.val + 1 = r)
  path : WallEdges r → ArcPath Γ
  start : ∀ e, (path e).start = vertex e.val.1
  finish : ∀ e, (path e).finish = vertex e.val.2
  positive : ∀ e, (path e).arcs ≠ []
  internal : ∀ e u, u ∈ (path e).toWalk.verts → u ∈ Set.range vertex →
    u = (path e).start ∨ u = (path e).finish
  disjoint : ∀ e f, e ≠ f → ∀ u ∈ (path e).toWalk.verts,
    u ∈ (path f).toWalk.verts → u ∈ Set.range vertex

/-- Lemma 13.2 (Rooted walls). A ring includes the internal vertices of its subdivided arcs. -/
def WallSubdivision.ring {Γ : GainMultidigraph V E Unit} (D : WallSubdivision Γ r)
    (i : Fin r) : Set V :=
  {u | ∃ e : WallEdges r, e.val.1.1 = i ∧ e.val.2.1 = i ∧ u ∈ (D.path e).toWalk.verts}

/-- Lemma 13.2 (Rooted walls). QΓ(X) is the strong component containing the bramble members
disjoint from X. Membership uses paths both ways in Γ − X. -/
def strongComponent (Γ : GainMultidigraph V E Unit) (ℬ : Finset (Finset V))
    (X : Finset V) : Set V :=
  {u | ∃ B ∈ ℬ, Disjoint B X ∧ ∃ w ∈ B, ∃ P Q : Walk Γ,
    P.start = u ∧ P.finish = w ∧ Q.start = w ∧ Q.finish = u ∧ P.Avoids X ∧ Q.Avoids X}

end GroupOptimization.DeltaModularIP.SignedCycles
