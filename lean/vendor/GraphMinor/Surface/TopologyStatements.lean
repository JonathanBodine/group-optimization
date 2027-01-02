-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The topological facts that Graph Minors VI–XIX use without proof

The papers use several theorems of plane and surface topology without proof, or with a reference
to the literature. This file states each of them as a `Prop`, in the form the papers use it, on
the definitions of `GraphMinor/Surface/Defs.lean`.

The statements, in order:
- the 2-sphere (`IsSphere`), the boundary of a closed disc (`DiscBoundaryStatement`), and cuffs
  (`CuffStatement`);
- the Jordan curve theorem (`JordanCurveStatement`) and the Schoenflies theorem
  (`SchoenfliesStatement`, `SphereDiscStatement`);
- discs: `O`-arcs and proper `I`-arcs in a closed disc (`DiscOArcStatement`, `DiscIArcStatement`),
  union and difference of discs (`DiscUnionStatement`, `DiscDifferenceStatement`), and crossing
  connected sets (`DiscCrossingStatement`);
- the model surfaces $\Sigma(a, b, c)$ (`SurfaceModel`), and their classification
  (`ClassificationStatement`, `ModelCriterionStatement`);
- cutting along arcs and pasting discs (`IsCutting`, `IsSimplerThan`, `CutIArcStatement`,
  `CutOArcStatement`, `PasteDiscStatement`, `SimplerWellFoundedStatement`);
- null-homotopic `O`-arcs (`EpsteinStatement`, `OpenDiscStatement`);
- moving points and arcs by homeomorphisms (`MoveCuffStatement`, `ParallelArcsStatement`,
  `SimilarArcsFiniteStatement`, `PushOffStatement`).

Each statement holds as written for the topological notions of `Defs.lean`. Two points differ from
the loose wording in the papers.

* Crossing connected sets: two arbitrary connected sets in a disc whose ends cross need not meet.
  With the axiom of choice one can split a disc into two disjoint dense connected sets (a
  Bernstein set and its complement). So `DiscCrossingStatement` asks for compact sets, which is
  what the papers use, and `DiscCrossingStatement.of_isPathConnected` deduces the form for
  path-connected sets.
* Parallel arcs: Graph Minors VII, (3.2), claim (1) must also ask that the homeomorphism fixes the
  ends of the arc. See `ParallelArcsStatement`.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology

universe u

/-! ## 1. The sphere, the boundary of a disc, and cuffs -/

/-- The manifold boundary of a closed disc is the image of the unit circle under every
homeomorphism from the closed unit disc onto it. This is the invariance of the boundary, and it
makes `discBd` the boundary that the papers mean. -/
def DiscBoundaryStatement : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] (Δ : Set S) (φ : ClosedUnitDisc ≃ₜ Δ),
    discBd Δ = (fun x => (φ x).1) '' {x | x.1 ∈ UnitCircle}

/-! ## 2. The Jordan curve theorem and the Schoenflies theorem -/

/-- `A` and `B` are the two components of the complement of `F`, and `F` is the frontier of
each. -/
def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F

/-! ## 3. Closed discs -/

/-- Two closed discs that meet exactly in a line `L` of both boundaries have a closed disc as
union. Its boundary consists of the two boundaries without the interior of `L`.
Graph Minors IX, Section 11 (page 67): "the union of $\Delta_0$ with all lawns is a closed disc";
Graph Minors XI, proof of (6.1) (page 88): "$\Delta = \Delta_1 \cup \Delta_2$ is a closed disc with
$bd(\Delta) = F$." -/
def DiscUnionStatement : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] [T2Space S] (Δ₁ Δ₂ L : Set S) (s t : S),
    IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → IsLineWithEnds L s t → Δ₁ ∩ Δ₂ = L →
    L ⊆ discBd Δ₁ → L ⊆ discBd Δ₂ →
    IsClosedDisc (Δ₁ ∪ Δ₂) ∧ discBd (Δ₁ ∪ Δ₂) = (discBd Δ₁ ∪ discBd Δ₂) \ (L \ {s, t})

/-- The pair `{a, c}` *crosses* `{b, d}` on `C`: the four points are distinct points of `C`, and
`b` and `d` lie in different components of `C \ {a, c}`. This is the crossing relation of Graph
Minors VI, Section 2 (page 117). -/
def PairsCrossOn {S : Type u} [TopologicalSpace S] (C : Set S) (a c b d : S) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
  a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
  connectedComponentIn (C \ {a, c}) b ≠ connectedComponentIn (C \ {a, c}) d

/-- Two compact connected sets in a closed disc `D` meet if their ends cross on `bd D`.
Graph Minors VI, Sections 2 and 3; Graph Minors IX, Section 1 (page 41). The sets of the papers
are paths and connected subgraphs of drawings, which are compact. For arbitrary connected sets
the statement fails (see the module docstring). -/
def DiscCrossingStatement : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] (D A B : Set S) (a c b d : S),
    IsClosedDisc D → A ⊆ D → B ⊆ D → IsCompact A → IsCompact B →
    IsConnected A → IsConnected B → a ∈ A → c ∈ A → b ∈ B → d ∈ B →
    PairsCrossOn (discBd D) a c b d → (A ∩ B).Nonempty

/-! ## 4. The surfaces $\Sigma(a, b, c)$ and their classification -/

/-! ## 5. Cutting along arcs and pasting discs -/

/-! ## 6. Null-homotopic `O`-arcs -/

/-! ## 7. Moving points and arcs by homeomorphisms -/

end GraphMinor.Surface
