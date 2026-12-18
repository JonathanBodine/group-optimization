module

public import GroupOptimization.Statements.Splitter
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# GraphicMatroids. Planar, graphic and cographic matroids

We use finite multigraphs with the zero-based vertex and edge indices of
`Polyhedra.Digraph`. Orientations distinguish the two ends of an edge, even for a loop.
Reduction of the incidence matrix modulo two gives the undirected cycle matroid.
A rotation of the edge ends specifies a combinatorial embedding component by component.
-/

@[expose] public section

namespace GroupOptimization.GraphicMatroids

open Set
open GroupOptimization.Polyhedra (Digraph)
open GroupOptimization.BinaryMatroids (Regular Represents)

variable {α β : Type} {v e : ℕ}

/-- The cycle matroid on all edge IDs of `G`, represented by its binary vertex-edge
incidence matrix. A loop gives a zero column and parallel edges keep distinct IDs. -/
def IsCycleMatroid (G : Digraph v e) (N : Matroid (Fin e)) : Prop :=
  N.E = univ ∧ Represents (G.incidence.map (fun z ↦ (z : ZMod 2))) N

/-- The edge labels of `G` give exactly the ground of `M` under an injective relabelling. -/
def Realizes (G : Digraph v e) (M : Matroid α) : Prop :=
  ∃ (N : Matroid (Fin e)) (label : Fin e ↪ α), IsCycleMatroid G N ∧ N.mapEmbedding label = M

def Graphic (M : Matroid α) : Prop :=
  ∃ (v e : ℕ) (G : Digraph v e), Realizes G M

def Cographic (M : Matroid α) : Prop := Graphic M.dual

/-! ## Spherical rotations and planar duality -/

/-- The darts of edge `j` are `(j, false)` at its tail and `(j, true)` at its head. -/
abbrev Dart (e : ℕ) := Fin e × Bool

def baseVertex (G : Digraph v e) (d : Dart e) : Fin v :=
  if d.2 then G.head d.1 else G.tail d.1

/-- Starting at a dart, cross its edge and take the next dart around the opposite vertex. -/
def faceStep (ρ : Equiv.Perm (Dart e)) : Equiv.Perm (Dart e) :=
  (Equiv.prodCongr (Equiv.refl (Fin e)) Equiv.boolNot).trans ρ

/-- Each orbit of the face walk counts once, including a singleton orbit.
Each isolated vertex has one face in its own spherical component. -/
abbrev Faces (G : Digraph v e) (ρ : Equiv.Perm (Dart e)) :=
  Quotient (Equiv.Perm.SameCycle.setoid (faceStep ρ)) ⊕
    {x : Fin v // ∀ d : Dart e, baseVertex G d ≠ x}

/-- The cycles of the rotation are precisely the nonempty vertex stars of darts.
The Euler equality is `V + F = E + 2c`, where `c` counts undirected components
including isolates. It says the orientable embedding has genus zero in every component. -/
def IsPlaneRotation (G : Digraph v e) (ρ : Equiv.Perm (Dart e)) : Prop :=
  (∀ d d', ρ.SameCycle d d' ↔ baseVertex G d = baseVertex G d') ∧
    v + Nat.card (Faces G ρ) = e + 2 * Nat.card (Quot (G.joined univ))

def PlanarGraph (G : Digraph v e) : Prop :=
  ∃ ρ, IsPlaneRotation G ρ

/-- A planar matroid has a graph realization admitting a spherical rotation. -/
def Planar (M : Matroid α) : Prop :=
  ∃ (v e : ℕ) (G : Digraph v e), PlanarGraph G ∧ Realizes G M

/-- Number the faces from zero. Dual edge `j` joins the faces of the two darts
of primal edge `j`. Equal face IDs give a dual loop. -/
noncomputable def dualGraph (G : Digraph v e) (ρ : Equiv.Perm (Dart e)) :
    Digraph (Nat.card (Faces G ρ)) e :=
  let faceID := fun d : Dart e ↦ Finite.equivFin (Faces G ρ) (Sum.inl (Quotient.mk _ d))
  ⟨fun j ↦ faceID (j, false), fun j ↦ faceID (j, true)⟩

/-- In a spherical rotation, the face dual realizes the dual matroid on the same edge
IDs. Conversely, graphicness of the dual detects planarity of the given graph
(Whitney, Truemper 10.2.13). -/
def PlanarDuality : Prop :=
  ∀ (v e : ℕ) (G : Digraph v e) (N : Matroid (Fin e)), IsCycleMatroid G N →
    (PlanarGraph G ↔ Cographic N) ∧
    ∀ ρ, IsPlaneRotation G ρ → IsCycleMatroid (dualGraph G ρ) N.dual

/-! ## The four excluded minors -/

/-- The ten edges of K₅ are the pairs `i < j` in lexicographic order, oriented from
`i` to `j`, on vertices 0 through 4. -/
def k5 : Digraph 5 10 :=
  ⟨![0, 0, 0, 0, 1, 1, 1, 2, 2, 3], ![1, 2, 3, 4, 2, 3, 4, 3, 4, 4]⟩

/-- The nine edges of K₃,₃ go from vertices 0,1,2 to vertices 3,4,5.
Edge `3*i + j` joins `i` to `3 + j` for `0 ≤ i,j < 3`. -/
def k33 : Digraph 6 9 :=
  ⟨![0, 0, 0, 1, 1, 1, 2, 2, 2], ![3, 4, 5, 3, 4, 5, 3, 4, 5]⟩

/-- A minor of `M` is isomorphic to `N`. Only the ground elements of `N` need
labels in the ambient type of `M`. The whole matroid can itself be the minor. -/
def HasMinorCopy (M : Matroid α) (N : Matroid β) : Prop :=
  ∃ label : N.E ↪ α, (N.mapSetEmbedding label).IsMinor M

/-- Truemper 10.4.2 and 10.2.11. Graphicness excludes the two bond matroids,
cographicness excludes the two cycle matroids, and planarity excludes all four. -/
def ExcludedMinorCriteria (M : Matroid α) (K₅ : Matroid (Fin 10)) (K₃₃ : Matroid (Fin 9)) : Prop :=
  let noBond := ¬ HasMinorCopy M K₅.dual ∧ ¬ HasMinorCopy M K₃₃.dual
  let noCycle := ¬ HasMinorCopy M K₅ ∧ ¬ HasMinorCopy M K₃₃
  (Graphic M ↔ noBond) ∧ (Cographic M ↔ noCycle) ∧ (Planar M ↔ noCycle ∧ noBond)

/-- Combinatorial planar duality, the equivalence of planarity with simultaneous
graphicness and cographicness (Truemper 10.4.3), and Tutte's tests on every finite
regular matroid. The two standard models use the full edge sets of K₅ and K₃,₃. -/
def Statement : Prop :=
  (∀ (v e : ℕ) (G : Digraph v e), ∃! N, IsCycleMatroid G N) ∧ PlanarDuality ∧
  (∀ (α : Type) [Fintype α] (M : Matroid α), Planar M ↔ Graphic M ∧ Cographic M) ∧
  ∀ K₅ K₃₃, IsCycleMatroid k5 K₅ → IsCycleMatroid k33 K₃₃ →
    ∀ (α : Type) [Fintype α] (M : Matroid α), Regular M → ExcludedMinorCriteria M K₅ K₃₃

end GroupOptimization.GraphicMatroids
