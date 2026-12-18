module

public import Challenges.GroupConstrainedIP.Relaxation
public import Challenges.GroupConstrainedIP.NodeDisplays

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Polyhedra. Rational polyhedra, totally unimodular matrices and networks

Rows of an inequality matrix index constraints and columns index variable coordinates.
Indices start at zero. All dimensions may vanish and the empty determinant is one.
Rational data have both a rational and a real realization. Convex and conic combinations
use scalars in the field of the realization. Integer lattices always use column vectors.
-/

@[expose] public section

namespace GroupOptimization.Polyhedra

open Matrix
open scoped BigOperators Matrix Pointwise

section Geometry

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}

/-- The closed half-spaces include their tight boundary. -/
def feasible (A : Mat K m n) (b : Vec K m) : Set (Vec K n) := {x | A *ᵥ x ≤ b}

/-- A nonempty convex face. This convention includes the whole nonempty polyhedron. -/
def Face (P F : Set (Vec K n)) : Prop := F.Nonempty ∧ Convex K F ∧ IsExtreme K P F

def MinimalFace (P F : Set (Vec K n)) : Prop :=
  Face P F ∧ ∀ G, Face P G → G ⊆ F → G = F

/-- The affine solution set of the selected tight equations, in the full ambient space. -/
def equations (A : Mat K m n) (b : Vec K m) (s : Finset (Fin m)) : Set (Vec K n) :=
  {x | ∀ i ∈ s, (A *ᵥ x) i = b i}

/-- For a nonempty feasible set this is exactly the space of two-sided recession directions. -/
def lineality (A : Mat K m n) : Submodule K (Vec K n) := LinearMap.ker A.mulVecLin

/-- Schrijver 8.4 and §8.5 (23). A vertex has a nonsingular selection of tight rows.
The row embedding is from the coordinate index into the constraint index. -/
def FacesAndVertices (A : Mat K m n) (b : Vec K m) : Prop :=
  let P := feasible A b
  (∀ F, MinimalFace P F ↔
    F.Nonempty ∧ F ⊆ P ∧ ∃ s, F = equations A b s) ∧
  (P.Nonempty → lineality A = ⊥ → (P.extremePoints K).Nonempty) ∧
  ∀ x, x ∈ P.extremePoints K ↔ x ∈ P ∧
    ∃ r : Fin n ↪ Fin m, (A.submatrix r id).det ≠ 0 ∧ ∀ j, (A *ᵥ x) (r j) = b (r j)

end Geometry

/-! ## Total unimodularity -/

def Ternary (a : ℤ) : Prop := a = 0 ∨ a = 1 ∨ a = -1

section Integrality

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}

/-- Bounds on both the variables and their row activities are inclusive. -/
def boundedActivities (A : Mat ℤ m n) (a b : Vec ℤ m) (l u : Vec ℤ n) : Set (Vec K n) :=
  {x | intVec K l ≤ x ∧ x ≤ intVec K u ∧
    intVec K a ≤ (A.map (fun z ↦ (z : K))) *ᵥ x ∧ (A.map (fun z ↦ (z : K))) *ᵥ x ≤ intVec K b}

end Integrality

/-- Split each chosen column set into `p` and its complement in the chosen set. -/
def BalancedColumnSums {m n : ℕ} (A : Mat ℤ m n) : Prop :=
  ∀ s : Finset (Fin n), ∃ p ⊆ s, ∀ i,
    Ternary ((∑ j ∈ p, A i j) - ∑ j ∈ s \ p, A i j)

/-- Ghouila–Houri (Schrijver 19.3(iv)), in both column and row form. The singleton tests
already force ternary entries. -/
def GhouilaHouri : Prop :=
  ∀ (m n : ℕ) (A : Mat ℤ m n),
    (TotallyUnimodular A ↔ BalancedColumnSums A) ∧
    (TotallyUnimodular A ↔ BalancedColumnSums A.transpose)

/-- Pivot at the unit entry `e = A r c`, using exactly the signs in Schrijver §19.4 (43).
The pivot entry becomes `-e`. The off-pivot block is the Schur complement. -/
def pivot {m n : ℕ} (A : Mat ℤ m n) (r : Fin m) (c : Fin n) : Mat ℤ m n :=
  let e := A r c
  fun i j ↦ if i = r then (if j = c then -e else e * A r j)
    else if j = c then e * A i c else A i j - e * A i c * A r j

/-- Each appended row is zero or has a single entry of sign ±1. -/
def UnitRows {m n : ℕ} (U : Mat ℤ m n) : Prop :=
  ∀ i, U i = 0 ∨ ∃ (j : Fin n) (s : ℤˣ), U i = Pi.single j (s : ℤ)

/-- Schrijver §19.4 (43), (44)(i). Arbitrary row/column selections include permutations,
deletions and repetitions. The block diagonal uses disjoint sums of the original labels. -/
def TUClosure : Prop :=
  ∀ (m n : ℕ) (A : Mat ℤ m n), TotallyUnimodular A →
    (∀ (r c : ℕ) (f : Fin r → Fin m) (g : Fin c → Fin n), TotallyUnimodular (A.submatrix f g)) ∧
    TotallyUnimodular A.transpose ∧
    (∀ (s : Fin m → ℤˣ) (t : Fin n → ℤˣ),
      TotallyUnimodular (fun i j ↦ (s i : ℤ) * A i j * (t j : ℤ))) ∧
    (∀ i j, |A i j| = 1 → TotallyUnimodular (pivot A i j)) ∧
    (∀ (r : ℕ) (U : Mat ℤ r n), UnitRows U → TotallyUnimodular (A.fromRows U)) ∧
    (∀ (c : ℕ) (U : Mat ℤ m c), UnitRows U.transpose → TotallyUnimodular (A.fromCols U)) ∧
    (∀ (r c : ℕ) (B : Mat ℤ r c), TotallyUnimodular B →
      TotallyUnimodular (Matrix.fromBlocks A 0 0 B))

/-- Schrijver §21.1 (7). Equal labelled zero patterns of two TU matrices admit a
factorization of their sign differences into row signs and column signs. -/
def UniqueSigning : Prop :=
  ∀ (m n : ℕ) (A B : Mat ℤ m n), TotallyUnimodular A → TotallyUnimodular B →
    (∀ i j, A i j = 0 ↔ B i j = 0) →
    ∃ (s : Fin m → ℤˣ) (t : Fin n → ℤˣ), ∀ i j, B i j = (s i : ℤ) * A i j * (t j : ℤ)

/-- A primitive nonzero integer kernel vector of inclusion-minimal support. The gcd
uses absolute values over all coordinates, so the two orientations are both circuits. -/
def ElementaryCircuit {I J : Type} [Fintype J] (A : Matrix I J ℤ) (c : J → ℤ) : Prop :=
  c ≠ 0 ∧ A *ᵥ c = 0 ∧ Finset.univ.gcd (fun j ↦ (c j).natAbs) = 1 ∧
    ∀ w, w ≠ 0 → A *ᵥ w = 0 → Function.support w ⊆ Function.support c →
      Function.support w = Function.support c

/-- Schrijver 4.1, lattice-index consequence. The submodule in the quotient is the
image of multiplication by `B` on integer columns. This includes dimension zero. -/
def LatticeIndex : Prop :=
  ∀ (n : ℕ) (B : Mat ℤ n n), B.det ≠ 0 →
    let Q := Vec ℤ n ⧸ LinearMap.range B.mulVecLin
    Finite Q ∧ Nat.card Q = B.det.natAbs

/-! ## Graphic incidence, network matrices and fundamental cycles -/

variable {v r s e : ℕ}

/-- Connectivity using the selected edge IDs in either direction, including the empty walk. -/
def Digraph.joined (G : Digraph v e) (S : Set (Fin e)) : Fin v → Fin v → Prop :=
  Relation.EqvGen fun a b ↦ ∃ j ∈ S, G.tail j = a ∧ G.head j = b

def Digraph.Connected (G : Digraph v e) : Prop := ∀ a b, G.joined Set.univ a b

/-- Each edge of a forest disconnects its own endpoints when deleted. -/
def Digraph.Forest (T : Digraph v r) : Prop :=
  ∀ i, ¬ T.joined {j | j ≠ i} (T.tail i) (T.head i)

def Digraph.Tree (T : Digraph v r) : Prop := T.Forest ∧ T.Connected

/-- Full edge set = forest edges (left summand) plus chords (right summand).
The forest is maximal precisely when each chord joins two vertices of the same component. -/
def SpanningForest (T : Digraph v r) (G : Digraph v s) : Prop :=
  T.Forest ∧ ∀ j, T.joined Set.univ (G.tail j) (G.head j)

def Digraph.select (G : Digraph v e) (f : Fin r → Fin e) : Digraph v r :=
  ⟨G.tail ∘ f, G.head ∘ f⟩

/-- Delete the specified vertex row. The surviving rows keep their original order. -/
def Digraph.reducedIncidence (G : Digraph (v + 1) e) (root : Fin (v + 1)) : Mat ℤ v e :=
  G.incidence.submatrix root.succAbove id

open scoped Classical in
/-- For tree edge `i`, take the component of its head after deletion. The change in its
indicator from chord tail to chord head is +1 for forward traversal, -1 for backward
traversal, and zero otherwise. Rows are tree edges and columns are chords. -/
noncomputable def pathMatrix (T : Digraph v r) (G : Digraph v s) : Mat ℤ r s :=
  fun i j ↦
    let shore := T.joined {h | h ≠ i} (T.head i)
    (if shore (G.head j) then 1 else 0) - (if shore (G.tail j) then 1 else 0)

/-- Schrijver §19.3 (31)–(35). The same vertex row is deleted in both incidence matrices.
The tree determinant is a unit, so all entries of the inverse product are integral. -/
def NetworkMatrices : Prop :=
  ∀ (n s : ℕ) (T : Digraph (n + 1) n) (G : Digraph (n + 1) s) (root : Fin (n + 1)), T.Tree →
    let L := T.reducedIncidence root
    let N := G.reducedIncidence root
    let M := pathMatrix T G
    L.det.natAbs = 1 ∧ L * M = N ∧ M = L⁻¹ * N ∧ TotallyUnimodular M

end GroupOptimization.Polyhedra
