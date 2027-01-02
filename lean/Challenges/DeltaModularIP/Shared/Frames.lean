module

public import Challenges.DeltaModularIP.BinaryStructure

/-!
# Cliques, graphic frames, grid cuts and walls
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cliques

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2

variable {E Θ I W K : Type} [Field K] [AddCommGroup W] [Module 𝔽₂ W]

/-- The explicit choice of f following Theorem 7.4, used in Propositions 7.8 and 7.9. -/
def f (k : ℕ) : ℕ :=
  if k ≤ 1 then 5 * k else k + 9 * k * (k + 1) ^ 2

/-- Section 7. The space E(Θ) of even subsets of Θ, represented by their binary indicators. -/
abbrev ev (Θ : Type) [Fintype Θ] := evenSpace Θ

/-- Section 7, conventions. The sum of the two units, zero when the vertices coincide. -/
def pair (u v : Θ) : Θ → 𝔽₂ := Pi.single u 1 + Pi.single v 1

/-- Section 7.2. A zero column or an ordinary pair. -/
def ZeroOrPair (x : Θ → 𝔽₂) : Prop := x = 0 ∨ ∃ u v, x = pair u v

/-- Section 7, conventions. Contract P and project to Q. The bijection reads
the remaining elements as the edges of the complete graph on n vertices. -/
def CliqueAfter (V : BinarySpace E) (P Q : Set E) (n : ℕ) : Prop :=
  Disjoint P Q ∧ ∃ f : CliqueEdge n ≃ ↥Q, ∀ y : CliqueEdge n → 𝔽₂,
    (∃ z ∈ V, (∀ e ∈ P, z e = 0) ∧ ∀ e, y e = z (f e)) ↔
      ∃ a : Fin n → 𝔽₂, ∀ e, y e = a e.val.1 + a e.val.2

/-- Section 7, conventions. An M(Kₙ)-minor on the specified set Q. -/
def CliqueOn (V : BinarySpace E) (Q : Set E) (n : ℕ) : Prop :=
  ∃ P, CliqueAfter V P Q n

/-- Proposition 7.3(iii). One bound on the smaller shore of every cut. -/
def SmallSides (V : BinarySpace E) (s : ℕ → ℕ) : Prop :=
  ∀ S : Set E, min S.ncard Sᶜ.ncard ≤ s (conn V S)

/-- Lemma 7.5. Every intersection with the identified subspace Q is spanned
by its pairs. The bound two allows zero, which does not affect the span. -/
def Modular (x : I → W) (Q : Submodule 𝔽₂ W) (t : W →ₗ[𝔽₂] (Θ → 𝔽₂)) : Prop :=
  ∀ S : Set I,
    let U := (Submodule.span 𝔽₂ (x '' S) ⊓ Q).map t
    U ≤ Submodule.span 𝔽₂ {z | z ∈ U ∧ (support z).ncard ≤ 2}

/-- Lemma 7.5. Split the original list and the adjoined copies of the pairs
independently. The cut order is the dimension of the intersection of the spans. -/
def SpanningSide (x : I → W) (Q : Submodule 𝔽₂ W) (t : W →ₗ[𝔽₂] (Θ → 𝔽₂)) : Prop :=
  let pairs := {q | q ∈ Q ∧ (support (t q)).ncard = 2}
  ∀ (S : Set I) (P : Set W), P ⊆ pairs →
    let A := Submodule.span 𝔽₂ P ⊔ Submodule.span 𝔽₂ (x '' S)
    let B := Submodule.span 𝔽₂ (pairs \ P) ⊔ Submodule.span 𝔽₂ (x '' Sᶜ)
    finrank 𝔽₂ ↥(A ⊓ B) ≤ 2 → A = ⊤ ∨ B = ⊤

variable {G U : Type} [AddCommGroup G]

/-- Section 7.3. An oriented graph with a gain in G on each edge.
Distinct edge identities allow parallel edges. -/
structure GainGraph (G U E : Type) where
  tail : E → U
  head : E → U
  η : E → G

/-- Theorem 7.6. Underlying adjacency using only edges in A. -/
def GainGraph.graph (H : GainGraph G U E) (A : Set E) : SimpleGraph U :=
  .fromRel fun u v ↦ ∃ e ∈ A, H.tail e = u ∧ H.head e = v

/-- Section 7.3. Shift at the head and subtract the shift at the tail. -/
def GainGraph.shift (H : GainGraph G U E) (φ : U → G) (e : E) :=
  H.η e + φ (H.head e) - φ (H.tail e)

/-- Theorem 7.6. One directed edge of every gain in G' for every ordered
pair of distinct vertices. -/
abbrev LabeledEdges (G' : AddSubgroup G) (n : ℕ) :=
  {ij : Fin n × Fin n // ij.1 ≠ ij.2} × ↥G'

/-- Theorem 7.6. A labeled K(G',n)-minor with edge set R in H. Shift first,
contract connected zero-gain branches, and keep precisely the indicated edges.
Shifts on contracted vertices pull back to constant shifts on their branches.
For an edge label a, the ordered pair a.1.val gives the tail index a.1.val.1 and head
index a.1.val.2 of distinct branches. The second component a.2.val is the required gain. -/
def GainGraph.LabeledMinor (H : GainGraph G U E) (G' : AddSubgroup G) (n : ℕ)
    (R : Set E) : Prop :=
  ∃ (φ : U → G) (C : Fin n → Set U) (e : LabeledEdges G' n ≃ ↥R),
    (Pairwise fun i j ↦ Disjoint (C i) (C j)) ∧
    (∀ i, ((H.graph {a | H.shift φ a = 0}).induce (C i)).Connected) ∧
    ∀ a, H.tail (e a) ∈ C a.1.val.1 ∧ H.head (e a) ∈ C a.1.val.2 ∧
      H.shift φ (e a) = a.2.val

/-- Section 7.3. A 2-connected induced subgraph remains connected after
any one vertex is deleted. -/
def TwoConnected (H : SimpleGraph U) (J : Set U) : Prop :=
  3 ≤ J.ncard ∧ (H.induce J).Connected ∧ ∀ u ∈ J, (H.induce (J \ {u})).Connected

/-- Section 7.3. A maximal 2-connected block
after deleting X, specified by its vertex set. -/
def BlockAfter (H : SimpleGraph U) (X J : Set U) : Prop :=
  Disjoint J X ∧ TwoConnected H J ∧
    ∀ J', J ⊆ J' → Disjoint J' X → TwoConnected H J' → J' = J

/-- Theorem 7.6(a). The distinguished block contains a strict majority
of the original representative edges of the labeled minor. -/
def GainGraph.Majority (H : GainGraph G U E) (R : Set E) (X J : Set U) : Prop :=
  BlockAfter (H.graph Set.univ) X J ∧
    R.ncard < 2 * {e | e ∈ R ∧ H.tail e ∈ J ∧ H.head e ∈ J}.ncard

/-- Theorem 7.6(a). Shifts make all gains of the block lie in G'.
Loops form separate blocks. -/
def GainGraph.BalancedOn (H : GainGraph G U E) (G' : AddSubgroup G) (J : Set U) : Prop :=
  ∃ φ, ∀ e, H.tail e ∈ J → H.head e ∈ J → H.tail e ≠ H.head e → H.shift φ e ∈ G'

/-- Section 7.3. Disjoint connected branches with an edge between every two. -/
structure CliqueModel (H : SimpleGraph U) (p : ℕ) where
  branch : Fin p → Set U
  disjoint : Pairwise fun i j ↦ Disjoint (branch i) (branch j)
  connected : ∀ i, (H.induce (branch i)).Connected
  adjacent : Pairwise fun i j ↦ Adjacent H (branch i) (branch j)

/-- Lemma 7.7. A vertex separation, with order given by the size of A ∩ B. -/
def Separation (H : SimpleGraph U) (A B : Set U) : Prop :=
  A ∪ B = Set.univ ∧ ¬ Adjacent H (A \ B) (B \ A)

/-! ### Frames and gained presentations (Section 7.3) -/

variable {C : Type}

/-- Section 7.3. A private dependency is a subset of a single cell or component
whose private coordinates sum to zero. -/
def Dependency (cell : E → C) (y : E → W) (c : C) (S : Finset E) : Prop :=
  (∀ e ∈ S, cell e = c) ∧ ∑ e ∈ S, y e = 0

/-- Section 7.3. A nonempty private dependency minimal under inclusion. -/
def ElementaryDependency (cell : E → C) (y : E → W) (c : C) (S : Finset E) : Prop :=
  Dependency cell y c S ∧ S.Nonempty ∧
    ∀ T ⊂ S, T.Nonempty → ¬ Dependency cell y c T

/-- Section 7.3. No nontrivial partition splits all private dependencies.
In a splitting, restriction of each dependency to either side is a dependency. -/
def ConnectedParts (cell : E → C) (y : E → W) : Prop :=
  ∀ c (A : Set E), (∃ e ∈ A, cell e = c) → (∃ e ∉ A, cell e = c) →
    ∃ S, Dependency cell y c S ∧ (∑ e ∈ S with e ∈ A, y e) ≠ 0

/-- Section 7.3. The contacts are the ordinary vertices seen in some reading
of a private dependency. For a frame they distinguish zero, links and stars. -/
def contacts (cell : E → C) (y : E → W) (x : E → Θ → 𝔽₂) (c : C) : Set Θ :=
  {v | ∃ S, Dependency cell y c S ∧ (∑ e ∈ S, x e) v ≠ 0}

/-- Section 7.3. Only stars get a new cell vertex. -/
abbrev Nodes (T : C → Set Θ) := Θ ⊕ {c // (T c).ncard = 3}

/-- Section 7.3. Clique models, blocks and separations only use adjacency. -/
def frameAdjacency (T : C → Set Θ) : SimpleGraph (Nodes T) :=
  .fromRel fun a b ↦ match a, b with
    | .inl u, .inl v => ∃ c, T c = {u, v}
    | .inr c, .inl v => v ∈ T c.val
    | _, _ => False

/-- Section 7.3. A graphic frame with small cells (Definition 6.9(2)).
We keep its ordinary vertices fixed when refining the cells. -/
structure Frame (E Θ : Type) [Fintype Θ] where
  C : Type
  [finiteCells : Fintype C]
  F : GraphicFrame E Θ C
  small : F.SmallCells

attribute [instance] Frame.finiteCells

/-- Section 7.3. Taking the quotient by K amounts to evaluating just the
linear forms that vanish on K. -/
def RepresentsMod (x : E → W) (K : Submodule 𝔽₂ W) (V : BinarySpace E) : Prop :=
  ∀ z, z ∈ V ↔ ∃ α : W →ₗ[𝔽₂] 𝔽₂, K ≤ LinearMap.ker α ∧ ∀ e, z e = α (x e)

/-- Section 7.3. Choose coordinates on a d-dimensional binary space. -/
abbrev Bits (d : ℕ) := Fin d → 𝔽₂

namespace Frame

variable [Fintype Θ] (Y : Frame E Θ)

/-- Section 7.3. Public and private coordinates of a frame column. -/
abbrev Ambient := (Θ → 𝔽₂) × (∀ c, Bits (Y.F.dim c))

/-- Section 7.3. Private part in the direct sum of the cells. -/
def priv (e : E) := (Y.F.column e).2

/-- Section 7.3. Ordinary vertices touched by the public readings of a cell. -/
def T := contacts Y.F.cell Y.priv (fun e ↦ (Y.F.column e).1)

/-- Proposition 7.8. Use the underlying adjacency when specifying the block. -/
def adjacency := frameAdjacency Y.T

/-- Section 7.3. All cells of the frame are connected. -/
def Connected := ConnectedParts Y.F.cell Y.priv

/-- Proposition 7.8. Split cells while keeping the public columns and all
private relations. The private spans can thus change bases independently. -/
def Refines (Z : Frame E Θ) : Prop :=
  (∀ e e', Y.F.cell e = Y.F.cell e' → Z.F.cell e = Z.F.cell e') ∧
    (∀ e, (Y.F.column e).1 = (Z.F.column e).1) ∧
    ∀ S : Finset E, (∑ e ∈ S, Y.priv e) = 0 ↔ (∑ e ∈ S, Z.priv e) = 0

/-- Proposition 7.8 and Theorem 7.10. At most c clique elements per cell. -/
def FewPerCell (Q : Set E) (c : ℕ) : Prop :=
  ∀ a, {e | e ∈ Q ∧ Y.F.cell e = a}.ncard ≤ c

/-- Section 7.3. The gained presentation with gain space of dimension g
and hidden space of dimension at most d. -/
def Gained (V : BinarySpace E) {g : ℕ} (η : E → Bits g) (d : ℕ) : Prop :=
  let lift := fun e ↦ (Y.F.column e, η e)
  ∃ K : Submodule 𝔽₂ (Y.Ambient × Bits g), finrank 𝔽₂ K ≤ d ∧
    K ≤ Submodule.span 𝔽₂ (Set.range lift) ∧
    (∀ a, ((0 : Y.Ambient), a) ∈ K → a = 0) ∧ RepresentsMod lift K V

/-- Section 7.3. Pin classes ignore gains and the hidden space. -/
def SamePin (P : Set E) (u v : Θ) : Prop :=
  (pair u v, 0) ∈ Submodule.span 𝔽₂ (Y.F.column '' P)

/-- Proposition 7.8(b). The ordinary vertices in a branch occupy one pin
class. Classes avoid X and are distinct. Different branch pairs use distinct
elements of Q, with equality of columns taken modulo the pin span. -/
def Pinned {m : ℕ} (P Q : Set E) (X : Set Θ) (M : CliqueModel Y.adjacency m) : Prop :=
  (∀ i, ∃ u, Sum.inl u ∈ M.branch i) ∧
    (∀ i j u v, Sum.inl u ∈ M.branch i → Sum.inl v ∈ M.branch j →
      (Y.SamePin P u v ↔ i = j)) ∧
    (∀ i u, Sum.inl u ∈ M.branch i → ∀ v ∈ X, ¬ Y.SamePin P u v) ∧
    ∃ q : CliqueEdge m ↪ ↥Q, ∀ a u v, Sum.inl u ∈ M.branch a.val.1 →
      Sum.inl v ∈ M.branch a.val.2 →
      (pair u v, 0) - Y.F.column (q a) ∈ Submodule.span 𝔽₂ (Y.F.column '' P)

/-- Proposition 7.8(b). A block after at most d ordinary vertex deletions,
containing the specified kind of clique model of order m. -/
def ModelIn (P Q : Set E) (d m : ℕ) (J : Set (Nodes Y.T)) : Prop :=
  ∃ (X : Set Θ) (M : CliqueModel Y.adjacency m), X.ncard ≤ d ∧
    BlockAfter Y.adjacency (Sum.inl '' X) J ∧ (∀ i, M.branch i ⊆ J) ∧ Y.Pinned P Q X M

/-- Proposition 7.8(c). An elementary private dependency reading a pair
traverses an edge or two arms in the block. All its endpoints and, for a
star, the center must belong to J. -/
def Traverses (J : Set (Nodes Y.T)) (S : Finset E) : Prop :=
  ∃ c u v, ElementaryDependency Y.F.cell Y.priv c S ∧ u ≠ v ∧
    (∑ e ∈ S, Y.F.column e).1 = pair u v ∧ Sum.inl u ∈ J ∧ Sum.inl v ∈ J ∧
    ∀ h : (Y.T c).ncard = 3, Sum.inr ⟨c, h⟩ ∈ J

/-- Proposition 7.8(c). After shifting the gains by ordinary vertex
potentials, all traversals in J take values in one subspace of dimension ≤ b. -/
def Balanced {g : ℕ} (η : E → Bits g) (J : Set (Nodes Y.T)) (b : ℕ) : Prop :=
  ∃ (G₀ : BinarySpace (Fin g)) (φ : Θ → Bits g), finrank 𝔽₂ G₀ ≤ b ∧
    ∀ S, Y.Traverses J S →
      (∑ e ∈ S, (η e + ∑ v, (Y.F.column e).1 v • φ v)) ∈ G₀

/-- Proposition 7.8(a)–(c) at one index. Move exactly three elements of Q
to P and use the same refinement for the presentation and the block. -/
def GainBalancing (V : BinarySpace E) (P Q : Set E) (k t d m : ℕ) : Prop :=
  ∃ (Z : Frame E Θ) (R : Set E), Z.Refines Y ∧ Z.Connected ∧ R ⊆ Q ∧ R.ncard = 3 ∧
    ∃ (g : ℕ) (η : E → Bits g) (J : Set (Nodes Z.T)), g ≤ t ∧ Z.Gained V η t ∧
      Z.ModelIn (P ∪ R) (Q \ R) d m J ∧ Z.Balanced η J (f k)

/-- Proposition 7.9, hypothesis at one index. Both dimensions and the number
of deletions are at most d. Gains of traversals in the block are already zero. -/
def ZeroGains (V : BinarySpace E) (P Q : Set E) (d m : ℕ) : Prop :=
  Y.Connected ∧ ∃ (g : ℕ) (η : E → Bits g) (J : Set (Nodes Y.T)),
    g ≤ d ∧ Y.Gained V η d ∧ Y.ModelIn P Q d m J ∧
    ∀ S, Y.Traverses J S → ∑ e ∈ S, η e = 0

end Frame

/-! ### Hub localization -/

/-- Proposition 7.9(a),(b). Ordinary vertices, hub, private spaces, columns and
hidden space. A component is assigned to a visible group or is invisible. -/
structure Hub (E : Type) where
  O : Type
  [vertices : Fintype O]
  a : ℕ
  parity : Bits a →ₗ[𝔽₂] 𝔽₂
  C : Type
  [components : Fintype C]
  component : E → C
  onto : Surjective component
  dim : C → ℕ
  /-- Proposition 7.9(a). For a column x, x.1.1 is its ordinary part on O,
  x.1.2 is its hub vector in A, and x.2 gives its private coordinates. -/
  column : E → ((O → 𝔽₂) × Bits a) × (∀ j, Bits (dim j))
  K₀ : Submodule 𝔽₂ (((O → 𝔽₂) × Bits a) × (∀ j, Bits (dim j)))
  B : Type
  [groups : Fintype B]
  /-- Proposition 7.9(a,b). An invisible component has value `none`. The value `some b`
  means that the component belongs to visible group `b`. -/
  group : C → Option B

attribute [instance] Hub.vertices Hub.components Hub.groups

namespace Hub

variable (H : Hub E)

/-- Proposition 7.9(a). The private coordinates of an element. -/
def priv (e : E) := (H.column e).2

/-- Proposition 7.9(a). The contacts of a component are read on private dependencies. -/
def contact := contacts H.component H.priv (fun e ↦ (H.column e).1.1)

/-- Proposition 7.9(a). Columns use only their component's private space,
its contacts and the hub, and have even total parity. -/
def Presentation (V' : BinarySpace E) (d : ℕ) : Prop :=
  H.a ≤ d ∧ finrank 𝔽₂ H.K₀ ≤ d ∧ RepresentsMod H.column H.K₀ V' ∧
    ConnectedParts H.component H.priv ∧
    (∀ e j, H.component e ≠ j → H.priv e j = 0) ∧
    (∀ e, support (H.column e).1.1 ⊆ H.contact (H.component e)) ∧
    ∀ e, (∑ v, (H.column e).1.1 v) + H.parity (H.column e).1.2 = 0

/-- Proposition 7.9(b). The contacts of a visible group, taken over its components. -/
def T (b : H.B) := {v | ∃ j, H.group j = some b ∧ v ∈ H.contact j}

/-- Proposition 7.9(b). Read the ordinary and hub parts of a private dependency. -/
def reading (S : Finset E) := (∑ e ∈ S, H.column e).1

/-- Proposition 7.9(b). A reading offered by an elementary dependency in the group. -/
def Reads (b : H.B) (z : (H.O → 𝔽₂) × Bits H.a) : Prop :=
  ∃ j S, H.group j = some b ∧ ElementaryDependency H.component H.priv j S ∧ H.reading S = z

/-- Proposition 7.9(b). One star component, reading exactly the even sets
on the three leaves, with zero hub part. -/
def Star (b : H.B) : Prop :=
  ∃ j, (∀ i, H.group i = some b ↔ i = j) ∧
    ∀ x h, (∃ S, Dependency H.component H.priv j S ∧ H.reading S = (x, h)) ↔
      x ∈ ev H.O ∧ support x ⊆ H.T b ∧ h = 0

/-- Proposition 7.9(b). A link reads the pair and offers every spoke type
it reads at both ends. Spoke types have odd hub parity. -/
def Link (b : H.B) : Prop :=
  ∃ u v, u ≠ v ∧ H.T b = {u, v} ∧ H.Reads b (pair u v, 0) ∧
    ∀ h, H.parity h = 1 →
      (H.Reads b (Pi.single u 1, h) ↔ H.Reads b (Pi.single v 1, h))

/-- Proposition 7.9(b). Partition precisely the visible components into
single-contact groups, links and stars. Each elementary reading is a hub
element, an ordinary pair or a spoke. -/
def Groups : Prop :=
  (∀ j, H.group j = none ↔ H.contact j = ∅) ∧
    (∀ b, (H.T b).ncard = 1 ∨ H.Link b ∨ ((H.T b).ncard = 3 ∧ H.Star b)) ∧
    ∀ b x h, H.Reads b (x, h) → x = 0 ∨
      (∃ u v, u ≠ v ∧ x = pair u v ∧ h = 0) ∨ (∃ v, x = Pi.single v 1 ∧ H.parity h = 1)

/-- Proposition 7.9. Use the underlying adjacency for branches and enclosures. -/
def adjacency := frameAdjacency H.T

/-- Proposition 7.9(c),(d). A separation of order at most ω whose first side
misses some branch of the chosen model. -/
def Enclosure {m : ℕ} (M : CliqueModel H.adjacency m) (ω : ℕ) (I : Set (Nodes H.T)) : Prop :=
  ∃ B, Separation H.adjacency I B ∧ (I ∩ B).ncard ≤ ω ∧ ∃ i, Disjoint I (M.branch i)

/-- Proposition 7.9(c). Count distinct links and stars with at least two
contacts outside I and at least one element of Q. -/
def survivors (Q : Set E) (I : Set (Nodes H.T)) : ℕ :=
  {b | 2 ≤ {v ∈ H.T b | Sum.inl v ∉ I}.ncard ∧
    ∃ e ∈ Q, H.group (H.component e) = some b}.ncard

/-- Proposition 7.9(d). One enclosure contains the ordinary support of the
hidden space and all contacts of groups with nonzero hidden private part. -/
def Local {m : ℕ} (M : CliqueModel H.adjacency m) (d : ℕ) : Prop :=
  ∃ I, H.Enclosure M d I ∧ ∀ z ∈ H.K₀,
    Sum.inl '' support z.1.1 ⊆ I ∧
    ∀ j b, H.group j = some b → z.2 j ≠ 0 → Sum.inl '' H.T b ⊆ I

end Hub

/-- Section 7.5. Differences of potentials on neighboring vertices. In
characteristic two these differences are sums. -/
def gridDifference (n : ℕ) :
    (Fin (n + 1) × Fin (n + 1) → 𝔽₂) →ₗ[𝔽₂] (GridEdge n → 𝔽₂) where
  toFun a := Sum.elim
    (fun e ↦ a (e.1.castSucc, e.2) - a (e.1.succ, e.2))
    (fun e ↦ a (e.1, e.2.castSucc) - a (e.1, e.2.succ))
  map_add' _ _ := by funext e; cases e <;> simp <;> abel
  map_smul' _ _ := by funext e; cases e <;> simp [mul_sub]

/-- Section 7.5. The cut space of the paper's gridₘ, with m vertices
per side, hence m − 1 unit squares. -/
def gridCut (m : ℕ) := LinearMap.range (gridDifference (m - 1))

/-- Theorem 7.12. A minor isomorphic to the grid cycle matroid. A row
space represents a matroid by its projection ranks. The minor uses grid edge
labels and has the same rank on every subset as the binary cut space. -/
def GridMatroidMinor (U : Submodule K (E → K)) (m : ℕ) : Prop :=
  ∃ W : Submodule K (GridEdge (m - 1) → K), CoordinateMinor U W ∧
    ∀ X, finrank K (proj W X) = finrank 𝔽₂ (proj (gridCut m) X)

/-- Section 7.6. Positions of the 2r by r grid, numbered from zero in
each direction, so that the parity of the coordinate sum is unchanged. -/
abbrev Position (r : ℕ) := Fin (2 * r) × Fin r

/-- Section 7.6. Direct edges rightwards and upwards for enumeration,
omitting vertical edges with even lower coordinate sum. -/
def WallStep {r : ℕ} (u v : Position r) : Prop :=
  (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ u.2.val + 1 = v.2.val ∧ (u.1.val + u.2.val) % 2 = 1)

/-- Section 7.6. Remove the two vertices of degree one. -/
def sites (r : ℕ) : Set (Position r) :=
  {u | 2 ≤ {v | WallStep u v ∨ WallStep v u}.ncard}

/-- Section 7.6. Edges of the elementary wall on the retained vertices. -/
abbrev WallEdge (r : ℕ) := {e : ↥(sites r) × ↥(sites r) // WallStep e.1.val e.2.val}

/-- Section 7.6. A subdivided wall of order r, with d e new internal vertices
on edge e. The edges of the resulting paths are identified with a subset of E. -/
structure Wall (E : Type) (r : ℕ) where
  order : 2 ≤ r
  d : WallEdge r → ℕ
  edges : Set E
  segment : ↥edges ≃ (Σ e, Fin (d e + 1))

namespace Wall

variable {r t : ℕ} (H : Wall E r)

/-- Section 7.6. Subdivision vertices are private to the path for their edge. -/
abbrev Vertex := ↥(sites r) ⊕ (Σ e, Fin (H.d e))

/-- Section 7.6. The initial endpoint of each successive segment on an edge. -/
def left (a : H.edges) : H.Vertex :=
  let e := (H.segment a).1
  Fin.cases (.inl e.val.1) (fun i ↦ .inr ⟨e, i⟩) (H.segment a).2

/-- Section 7.6. The final segment ends at the other original vertex. -/
def right (a : H.edges) : H.Vertex :=
  let e := (H.segment a).1
  Fin.lastCases (.inl e.val.2) (fun i ↦ .inr ⟨e, i⟩) (H.segment a).2

/-- Theorem 7.15. The cut space on the wall's actual edge labels. -/
def cut : BinarySpace ↥H.edges :=
  LinearMap.range ({
    toFun := fun a : H.Vertex → 𝔽₂ ↦ fun e ↦ a (H.left e) + a (H.right e)
    map_add' := by intro a b; funext e; simp; abel
    map_smul' := by intro z a; funext e; simp [mul_add] } :
    (H.Vertex → 𝔽₂) →ₗ[𝔽₂] (H.edges → 𝔽₂))

/-- Theorem 7.16. Choose a direction on each segment. The value true
takes the right endpoint as head, false takes the left. -/
def grad (orientation : H.edges → Bool) : RationalSpace ↥H.edges :=
  LinearMap.range ({
    toFun := fun a : H.Vertex → ℚ ↦ fun e ↦
      if orientation e then a (H.right e) - a (H.left e) else a (H.left e) - a (H.right e)
    map_add' := by intro a b; funext e; by_cases h : orientation e <;> simp [h] <;> abel
    map_smul' := by intro z a; funext e; by_cases h : orientation e <;> simp [h, mul_sub] } :
    (H.Vertex → ℚ) →ₗ[ℚ] (H.edges → ℚ))

/-- Theorem 7.16. A subgraph keeps the same edge identities and endpoints,
up to an embedding of its vertices and reversal of segment directions. -/
def Subwall (H' : Wall E t) : Prop :=
  ∃ (h : H'.edges ⊆ H.edges) (ι : H'.Vertex ↪ H.Vertex), ∀ e : H'.edges,
    let a : H.edges := ⟨e.val, h e.property⟩
    (ι (H'.left e) = H.left a ∧ ι (H'.right e) = H.right a) ∨
    (ι (H'.left e) = H.right a ∧ ι (H'.right e) = H.left a)

end Wall

end GroupOptimization.DeltaModularIP.Cliques

namespace GroupOptimization.DeltaModularIP.GraphicFrames

open Module Function
open scoped Classical
local notation "𝔽₂" => ZMod 2

open Cliques (ev pair Modular SpanningSide CliqueModel)

variable {C : Type} {T : BinarySpace C}

/-- Appendix C.3. A coordinate basis is a set of slots on which projection is bijective. -/
structure CoordinateBasis (T : BinarySpace C) where
  J : Set C
  bijective : IsCoordinateBasis T J

/-- Lemma C.1. The row of slot i is the preimage of its unit vector. -/
def CoordinateBasis.row (B : CoordinateBasis T) (i : B.J) : C → 𝔽₂ :=
  ((Equiv.ofBijective _ B.bijective).symm (Pi.single i 1)).val

/-- Lemma C.1. Two different rows are adjacent when their supports meet. -/
def CoordinateBasis.overlapGraph (B : CoordinateBasis T) : SimpleGraph B.J where
  Adj i j := i ≠ j ∧ ¬ Disjoint (support (B.row i)) (support (B.row j))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun d ↦ h.2 d.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Lemma C.1(ii). The coordinates used by the rows of one overlap component. -/
def CoordinateBasis.componentSupport (B : CoordinateBasis T)
    (K : B.overlapGraph.ConnectedComponent) : Set C :=
  ⋃ i ∈ K.supp, support (B.row i)

/-- Lemma C.1(ii). The summand generated by the rows of one component. -/
def CoordinateBasis.componentSpan (B : CoordinateBasis T)
    (K : B.overlapGraph.ConnectedComponent) : BinarySpace C :=
  Submodule.span 𝔽₂ (B.row '' K.supp)

/-- Lemma C.1(ii). Include an individual part for each unused coordinate. -/
def CoordinateBasis.parts (B : CoordinateBasis T) : Set (Set C) :=
  Set.range B.componentSupport ∪ {A | ∃ e : C, A = {e} ∧ ∀ i, B.row i e = 0}

/-- Appendix C.3. Restriction to S, extended by zero, preserves the space precisely
when the space splits along S and its complement. -/
def SplitsAlong (T : BinarySpace C) (S : Set C) : Prop :=
  ∀ x ∈ T, S.indicator x ∈ T

/-- Lemma C.1(ii). The intrinsic components are the minimal nonempty splitting sets. -/
def Component (T : BinarySpace C) (S : Set C) : Prop :=
  S.Nonempty ∧ SplitsAlong T S ∧ ∀ R ⊆ S, R.Nonempty → SplitsAlong T R → R = S

/-- Lemma C.1(ii) and Section 7.3. No direct splitting along a nontrivial partition. -/
def NoSplitting (T : BinarySpace C) : Prop :=
  ∀ S : Set C, S.Nonempty → SplitsAlong T S → S = Set.univ

variable {X W : Type} [AddCommGroup W] [Module 𝔽₂ W]

/-- Appendix C.3. A relation w has trace ∑ e, w e • x e. -/
def columnSum [Fintype X] (x : X → W) : (X → 𝔽₂) →ₗ[𝔽₂] W :=
  ∑ e, (LinearMap.proj e : (X → 𝔽₂) →ₗ[𝔽₂] 𝔽₂).smulRight (x e)

/-- Lemma C.2. Relations modulo 𝓗 are words whose column sum lies in 𝓗. -/
def relations [Fintype X] (x : X → W) (𝓗 : Submodule 𝔽₂ W) : BinarySpace X :=
  𝓗.comap (columnSum x)

/-- Lemma C.2. The span ⟨S⟩ of the columns indexed by S. -/
def columnSpan (x : X → W) (S : Set X) : Submodule 𝔽₂ W := Submodule.span 𝔽₂ (x '' S)

/-- Lemma C.2. B_F consists of the traces of relations supported in F. -/
def traceSpace (x : X → W) (𝓗 : Submodule 𝔽₂ W) (F : Set X) : Submodule 𝔽₂ W :=
  columnSpan x F ⊓ 𝓗

variable {Θ E D G : Type} [Fintype Θ]

/-- Lemmas C.3 and C.5. Even sets supported on T, extended by zero. -/
def evenOn (T : Set Θ) : BinarySpace Θ :=
  ev Θ ⊓ LinearMap.ker (read 𝔽₂ (Subtype.val : ↥(Tᶜ) → Θ))

/-- Section 7.3. Positions of a cell of the frame Y. -/
abbrev Cell (Y : GraphicFrame E Θ D) (c : D) := {e // Y.cell e = c}

/-- Lemma C.3. The private dependencies are the words on the cell with zero private sum. -/
def privateDependencies [Fintype E] (Y : GraphicFrame E Θ D) (c : D) : BinarySpace (Cell Y c) :=
  LinearMap.ker (columnSum fun e : Cell Y c ↦ (Y.column e).2 c)

/-- Lemma C.3. A word reads the sum of the public parts of its columns. -/
def reading [Fintype E] (Y : GraphicFrame E Θ D) (c : D) :
    (Cell Y c → 𝔽₂) →ₗ[𝔽₂] (Θ → 𝔽₂) :=
  columnSum fun e : Cell Y c ↦ (Y.column e).1

variable {V : Type} {p : ℕ} {H : SimpleGraph V}

/-- Lemma C.4 (Enclosures). The first side of the separation contains S and misses
a branch. Take S = ∅ when no set is prescribed. The separation conditions say that
the sides cover the vertices and every neighbor of a vertex of I ∖ B lies in I. -/
def Encloses (K : CliqueModel H p) (S I B : Set V) : Prop :=
  ((∀ v, v ∈ I ∨ v ∈ B) ∧ ∀ ⦃u v⦄, H.Adj u v → u ∈ I → u ∉ B → v ∈ I) ∧
    S ⊆ I ∧ ∃ i, Disjoint (K.branch i) I

end GroupOptimization.DeltaModularIP.GraphicFrames
