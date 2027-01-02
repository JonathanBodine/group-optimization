module

public import Challenges.DeltaModularIP.Optimization

/-!
# Spaces along a tree (Theorem 1.3 and Section 4)

The vertex set and the coordinate set are numbered separately. A coordinate
belongs to the part of the leaf named in its entry of the leaf array.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open GroupSFM.Machine
open scoped Classical

variable {n v : ℕ}

namespace Box

variable (B : Box n)

/-- Section 2.3. A crossed pair of finite endpoints gives immediate infeasibility. -/
def Crossed : Prop := ∃ i a b, B.lower i = some a ∧ B.upper i = some b ∧ b < a

/-- Theorem 1.3. All coordinates have both endpoints. -/
def Bounded : Prop := ∀ i, (B.lower i).isSome ∧ (B.upper i).isSome

/-- Theorem 1.3. W is the largest finite width, or the stated circuit-based
bound when any endpoint is missing. Use zero after immediate rejection. -/
def width (g cInf : ℕ) : ℕ :=
  if B.Crossed then 0 else if B.Bounded then
    Finset.univ.sup fun i ↦ ((B.upper i).getD 0 - (B.lower i).getD 0).toNat
  else 2 * (n + g) * cInf

/-- Theorem 1.3. Only a box with an infinite endpoint needs a supplied circuit bound. -/
def CircuitBound (L : RationalSpace (Fin n)) (cInf : ℕ) : Prop :=
  ¬ B.Crossed → ¬ B.Bounded →
    1 ≤ cInf ∧ ∀ z, Circuit L z → ∀ i, (z i).natAbs ≤ cInf

end Box

/-- Theorem 1.3(i). Maximize the number of distinct classes modulo the section.
Count one integral representative per class, lying in the projected affine
space and in a common box. Each interval may be extended to width exactly W. -/
def ω {E : Type} (L : RationalSpace E) (y₀ : E → ℚ) (W : ℕ) (S : Set E) : ℕ :=
  sSup {m : ℕ | ∃ (a : S → ℤ) (y : Fin m → S → ℤ),
    (∀ i, (fun j ↦ (y i j : ℚ) - y₀ j) ∈ proj L S ∧
      ∀ j, a j ≤ y i j ∧ y i j ≤ a j + (W : ℤ)) ∧
    Pairwise fun i j ↦ (fun e ↦ (y i e : ℚ) - y j e) ∉ sect L S}

/-- Section 1.4. A tree of maximum degree three and a partition into nonempty
leaf parts. A one-vertex tree has a single leaf. -/
structure SpaceTree (n v : ℕ) where
  graph : SimpleGraph (Fin v)
  tree : graph.IsTree
  degree : ∀ u, (graph.neighborSet u).ncard ≤ 3
  leaf : Fin n → Fin v
  parts : ∀ u, (graph.neighborSet u).ncard ≤ 1 ↔ ∃ i, leaf i = u

namespace SpaceTree

variable (T : SpaceTree n v) (L : RationalSpace (Fin n))

/-- Section 1.4. Coordinates carried at vertex u, empty at an internal vertex. -/
def part (u : Fin v) : Set (Fin n) := {i | T.leaf i = u}

/-- Theorem 1.3. Only leaf sections have a minor promise. -/
def LeafBounds (D k : ℕ) : Prop :=
  ∀ u, (T.part u).Nonempty → μ (sect L (T.part u)) ≤ D ∧ conn L (T.part u) ≤ k

/-- Section 1.4. The component of u after deleting the edge uw. -/
def side (u w : Fin v) : Set (Fin v) :=
  {x | (T.graph.deleteEdges {s(u, w)}).Reachable u x}

/-- Section 1.4. The shore on the side of u is the union of its component's parts. -/
def shore (u w : Fin v) : Set (Fin n) := T.leaf ⁻¹' T.side u w

/-- Section 1.4. Edge order is connectivity at either of its shores. -/
def order (u w : Fin v) : ℕ := conn L (T.shore u w)

/-- Theorem 1.3(i). B(o) takes the maximum over all edges, using the side away from o. -/
def rootBound (y₀ : Fin n → ℚ) (W : ℕ) (o : Fin v) : ℕ :=
  max 1 (sSup {b | ∃ u w, T.graph.Adj u w ∧ o ∉ T.side u w ∧
    ω L y₀ W (T.shore u w) = b})

/-- Theorem 1.3(i). Minimize B(o) over all vertices, including leaves. -/
def B (y₀ : Fin n → ℚ) (W : ℕ) : ℕ := sInf (Set.range (T.rootBound L y₀ W))

/-- Theorem 1.3(ii). A shore has integral equations for the section with the
specified entry bound. No matrix witnessing this property is given to the program. -/
def Light (S : Set (Fin n)) (cEq : ℝ) : Prop :=
  ∃ (m : ℕ) (Q : Matrix (Fin m) S ℤ), kernel Q = sect L S ∧
    ∀ i j, |(Q i j : ℝ)| ≤ cEq

/-- Theorem 1.3(ii). Every edge has bounded order and at least one light shore. -/
def EquationCriterion (k : ℕ) (cEq : ℝ) : Prop :=
  ∀ u w, T.graph.Adj u w → T.order L u w ≤ k ∧
    (Light L (T.shore u w) cEq ∨ Light L (T.shore w u) cEq)

/-- Theorem 1.3(i). The adjacency table and leaf of each coordinate. -/
def input : Value :=
  .pair (.vec v fun i ↦ .vec v fun j ↦ .bit (decide (T.graph.Adj i j)))
    (.vec n fun i ↦ .idx (T.leaf i).val)

/-- Theorem 1.3(i). Supply the presentation, box and tree. Only in the infinite
case does the last field carry the additional integer register cInf. -/
def problemInput {p : ℕ} (A : Presentation n p) (box : Box n) (cInf : ℕ) : Value :=
  .pair (.pair A.input box.input) (.pair T.input
    (if box.Bounded then .bit false else .pair (.bit true) (.rat cInf)))

end SpaceTree

end GroupOptimization.DeltaModularIP
