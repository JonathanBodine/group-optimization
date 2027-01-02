module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.Readouts
public import Challenges.DeltaModularIP.Shared.Charts
public import Challenges.DeltaModularIP.Shared.BoundarySystems

/-!
# The graphic amalgam at a deep disk or an apex grid (Appendix D.24)

On E ⊕ Θ, Sum.elim w a pairs physical readings with interface potentials. Adjoining a graph
with edges F changes the physical labels to E ⊕ F. The specialized exterior of Theorem 9.10
uses E ⊕ 𝓘. If a basis B contains all inputs, pinning Sum.inl ⁻¹' B leaves the inputs free.

Both pair-generation tests use `GraphicReadouts.PairGeneratingOn`. One reads the physical
coordinates indexed by Y ⊆ E directly, the other pins Sum.inl '' Y. Both error bounds use
`Disk.admitsErrorWith` on these same zero constraints.

Multigraph uses left and right for the tail and head of Disk.Graph and contracts by vertex
quotients. Paths keep the same vertex and edge lists. Gradients add endpoint values over 𝔽₂.
Drawings place vertices in the plane and take components in its one-point compactification.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.DiskAmalgam

open Function Matrix
open Set (range)
open scoped Classical
open BinaryCharts (spd CoordinateBasis)
open GraphicReadouts renaming EvenRelation → EvenOutputs
open UniqueMinor renaming pathWidth → pw

variable {E F V Θ Θ₁ R 𝓘 : Type}

/-! ## Statements in Appendix D.24 -/

/-- Equation (D.5), Gluing the exterior system to the inside. In a deep disk or
an apex grid the space consists exactly of the pairs (w,∇a') compatible at the
interface. Adding the two zero extensions writes the pair on the original labels. -/
theorem gluingExteriorSystem [Fintype E] [Fintype V] [Fintype Θ]
    (G : Readings E V) (I : Set E) (θ : Θ ↪ V) (n : ℕ) (hn : 1 ≤ n)
    (h : (I ⊆ G.edges ∧ G.DeepDisk I θ n) ∨
      ∃ O, G.Separation I θ O ∧ G.ApexWithLevels I θ O n) :
    ∀ z, z ∈ G.space ↔ ∃ (w : Bits E) (a' : Bits V),
      Sum.elim w (a' ∘ θ) ∈ G.exterior I θ ∧ z = w + insideDifferences G.Γ I a' := by
  sorry

/-- Lemma D.51 (Exterior systems). There is a unique right side 𝒩 killing constants.
The vertex relation is an even graph on the row space of ℛ. At each column basis
its chart gives the pinned system. The chart bound gives error b₁(c), and on a
nonempty cyclic list the right side factors through gap incidence. -/
theorem exteriorSystems [Fintype E] [Fintype Θ] [Fintype R]
    (S : System E Θ) (hfree : Free S) (hinv : TranslationInvariant S)
    (ℛ : Matrix R E (ZMod 2)) (hrows : LinearIndependent (ZMod 2) ℛ.row)
    (hker : ∀ w, ℛ *ᵥ w = 0 ↔ Sum.elim w 0 ∈ S)
    (b₁ : ℕ → ℕ) (hb₁ : ThreeBasesBound b₁) :
    ∃ 𝒩 : Matrix R Θ (ZMod 2),
      Presents S ℛ 𝒩 ∧ (∀ 𝒩', Presents S ℛ 𝒩' → 𝒩' = 𝒩) ∧ 𝒩 *ᵥ 1 = 0 ∧
      (∀ y v, Sum.elim y v ∈ Sᵥ S ↔ ∃ z, y = ℛᵀ *ᵥ z ∧ v = 𝒩ᵀ *ᵥ z) ∧
      EvenOutputs (Sᵥ S) ∧
      (∃ P, IsReadout (Sᵥ S) (LinearMap.range ℛᵀ.mulVecLin) P) ∧
      (∀ I, CoordinateBasis (LinearMap.range ℛᵀ.mulVecLin) I ↔ ColumnBasis ℛ I) ∧
      (∀ I, ∀ hI : ColumnBasis ℛ I,
        let T := chart ℛ 𝒩 I hI
        HasChartRows (Sᵥ S) I T ∧ ∀ w a, Sum.elim w a ∈ pinTo S I ↔ w = T *ᵥ a) ∧
      (∀ c, (∀ I, ∀ hI : ColumnBasis ℛ I, spd (chart ℛ 𝒩 I hI) ≤ c) →
        AdmitsError (Sᵥ S) (b₁ c)) ∧
      ∀ (d : ℕ) (_ : 0 < d) (C : Fin d ≃ Θ), ∃ ℋ : Matrix R Θ (ZMod 2),
        𝒩 = ℋ * incGap C ∧
        (∀ w a, Sum.elim w a ∈ S ↔ ℛ *ᵥ w = ℋ *ᵥ (incGap C *ᵥ a)) ∧
        ∀ I, ∀ hI : ColumnBasis ℛ I, chart ℛ 𝒩 I hI = cycd C (chart ℛ ℋ I hI) := by
  sorry

/-- Lemma D.52 (Vertex relations under gluing). Adjoining a graph imposes the
vertex parity equations. Identification sums outputs, and pins and projections
are interchanged. Each operation preserves the error bound, which also bounds
the distance of the dual glued space to a graphic amalgam. -/
theorem vertexRelationsUnderGluing [Fintype E] [Fintype Θ] (S : System E Θ) (b : ℕ) :
    (∀ {V F Θ₁ : Type} [Fintype V] [Fintype F] [Fintype Θ₁]
        (Γ : Multigraph V F) (θ : Θ ↪ V) (θ₁ : Θ₁ ↪ V),
      let S' := adjoin S Γ θ θ₁
      (∀ y x v', Sum.elim (Sum.elim y x) v' ∈ Sᵥ S' ↔
        ∃ v, Sum.elim y v ∈ Sᵥ S ∧ inc Γ x + push θ v + push θ₁ v' = 0) ∧
      (AdmitsError (Sᵥ S) b → AdmitsError (Sᵥ S') b)) ∧
    (∀ (u₁ u₂ : Θ), u₁ ≠ u₂ → ∀ {Θ₁ : Type} [Fintype Θ₁] (p : Θ → Θ₁),
      Identifies p u₁ u₂ →
      let S'' := identify S p
      (∀ y v'', Sum.elim y v'' ∈ Sᵥ S'' ↔ ∃ v, Sum.elim y v ∈ Sᵥ S ∧ v'' = push p v) ∧
      (AdmitsError (Sᵥ S) b → AdmitsError (Sᵥ S'') b)) ∧
    (∀ q : E,
      let I := ({q} : Set E)ᶜ
      Sᵥ (pinTo S I) = projectTo (Sᵥ S) I ∧ Sᵥ (projectTo S I) = pinTo (Sᵥ S) I ∧
      (AdmitsError (Sᵥ S) b →
        AdmitsError (Sᵥ (pinTo S I)) b ∧ AdmitsError (Sᵥ (projectTo S I)) b)) ∧
    (∀ {V F : Type} [Fintype V] [Fintype F] (Γin : Multigraph V F) (θ : Θ ↪ V),
      AdmitsError (Sᵥ S) b → ∃ W, GraphicAmalgam W (range (Sum.inl : E → E ⊕ F)) ∧
        dist (dual (glued S Γin θ)) W ≤ b) := by
  sorry

/-- Equation (D.6), Orthogonality test under gluing. Under the standing hypotheses
of Lemma D.52(1), membership of (y,x,v') in the new vertex relation is exactly
vanishing of this pairing on every compatible physical vector and potential.
The nonnegative error parameter plays no role in the test. -/
theorem gluingOrthogonalityTest [Fintype E] [Fintype Θ] [Fintype F] [Fintype V] [Fintype Θ₁]
    (S : System E Θ) (_b : ℕ) (Γ : Multigraph V F) (θ : Θ ↪ V) (θ₁ : Θ₁ ↪ V)
    (y : Bits E) (x : Bits F) (v' : Bits Θ₁) :
    Sum.elim (Sum.elim y x) v' ∈ Sᵥ (adjoin S Γ θ θ₁) ↔
      ∀ w a', Sum.elim w (a' ∘ θ) ∈ S →
        y ⬝ᵥ w + (inc Γ x + push θ₁ v') ⬝ᵥ a' = 0 := by
  sorry

/-- Equation (D.7), Error bound at a linked boundary. With p = max(3,⌈m₀/4⌉),
take the maximum of the apex, annular and small-interface bounds. -/
theorem linkedBoundaryError (k : ℕ) (B : TestBounds k) :
    B.bL = max (max (B.b₁ (B.c₃ + 1)) (B.b₂ B.c')) (4 * B.p) := by
  sorry

/-- Lemma D.53 (Tests at a linked boundary). For a free translation invariant
system with at most k nonregular layers after gluing, the apex test gives vertex
error bL. A short cyclic list gives vertex error d without a drawing assumption.
On a long list the annulus test gives vertex or gap error bL. -/
theorem testsAtLinkedBoundary [Fintype E] [Fintype Θ] [Fintype V] [Fintype F]
    (k : ℕ) (B : TestBounds k) (S : System E Θ) (hfree : Free S)
    (hinv : TranslationInvariant S) (Γ : Multigraph V F) (θ : Θ ↪ V)
    (hlayers : layers (glued S Γ θ) ≤ k) :
    (∀ o, LinkedApex Γ θ o → AdmitsError (Sᵥ S) B.bL) ∧
    ∀ (d : ℕ) (_ : 1 ≤ d) (C : Fin d ≃ Θ),
      (d < 4 * B.p → AdmitsError (Sᵥ S) d) ∧
      (4 * B.p ≤ d → LinkedAnnulus Γ θ C B.p →
        AdmitsError (Sᵥ S) B.bL ∨ AdmitsError (Sg S C) B.bL) := by
  sorry

/-- Lemma D.54 (Gluing disks). If two polygonal closed disks meet in a common
boundary arc, their union is a polygonal closed disk with boundary given by
the two complementary closed arcs. -/
theorem gluingDisks (D' D'' : Set Sphere) (h' : PolygonalDisk D') (h'' : PolygonalDisk D'')
    (harc : ∃ x y, PolygonalArc (D' ∩ D'') x y)
    (hboundary : D' ∩ D'' ⊆ frontier D' ∩ frontier D'') :
    PolygonalDisk (D' ∪ D'') ∧
      frontier (D' ∪ D'') = closure (frontier D' \ (D' ∩ D'')) ∪
        closure (frontier D'' \ (D' ∩ D'')) := by
  sorry

/-- Lemma D.55 (Contracting edges of disjoint cycles). Let F contain only edges of the given
pairwise vertex-disjoint cycles and no whole cycle. A polygonal drawing of Γ/F can stay fixed
off Nb and on unaffected edges. Each cycle survives, possibly as a loop, preserving sides off Nb. -/
theorem contractingEdgesOfDisjointCycles [Fintype V] [Fintype E] (Γ : Multigraph V E)
    (δ : Drawing Γ) (q : ℕ) (C : Fin q → Γ.Cycle)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (range (C i).vertex) (range (C j).vertex))
    (F : Set E) (hF : F ⊆ ⋃ i, range (C i).edge) (hproper : ∀ i, ¬ range (C i).edge ⊆ F)
    (Nb : Set Sphere) (hNb : δ.edges F ⊆ interior Nb) :
    ∃ δ' : Drawing (Γ.contract F), AgreesOff δ F δ' Nb ∧
      ∀ i, PreservesCycle δ F δ' Nb (C i) := by
  sorry

/-- Lemma D.56 (Thickening arcs). A disk can be enlarged along disjoint paths
inside any given neighborhood. Its intersection with the subgraph consists
precisely of the old contacts and the path tips, all on the new boundary. -/
theorem thickeningArcs [Fintype V] [Fintype E] (Γ : Multigraph V E) (δ : Drawing Γ)
    (Dplus : Set Sphere) (hD : PolygonalDisk Dplus)
    (W : Set V) (A : Set E) (hsub : Γ.ends A ⊆ W)
    (Y₀ : Set V) (hcontact : Dplus ∩ δ.subgraph W A = δ.point '' Y₀)
    (hboundary : δ.point '' Y₀ ⊆ frontier Dplus)
    (ℓ : ℕ) (P : Fin ℓ → Γ.Path)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex))
    (hpaths : ∀ i, Disjoint (range (P i).edge) A ∧
      δ.arc (P i) ∩ Dplus = {δ.point (P i).first} ∧ δ.point (P i).first ∉ δ.subgraph W A ∧
      δ.arc (P i) ∩ δ.subgraph W A = {δ.point (P i).last})
    (Nb : Set Sphere) (hNb : (Dplus ∪ ⋃ i, δ.arc (P i)) ⊆ interior Nb) :
    ∃ D, PolygonalDisk D ∧ (Dplus ∪ ⋃ i, δ.arc (P i)) ⊆ D ∧ D ⊆ Nb ∧
      D ∩ δ.subgraph W A = δ.point '' Y₀ ∪ range (fun i ↦ δ.point (P i).last) ∧
      (δ.point '' Y₀ ∪ range (fun i ↦ δ.point (P i).last)) ⊆ frontier D := by
  sorry

/-- Lemma D.57 (Crossing paths and path-width). Suppose the cut space has path-width
at most cpw and the m + 2 pairwise disjoint vertex sets each induce a connected
subgraph. If m ≥ cpw + 2 and every path between the end sets meets every set,
there are at most cpw + 1 vertex-disjoint paths between the end sets. -/
theorem crossingPathsAndPathWidth [Fintype V] [Fintype E] (cpw m : ℕ) (hm : cpw + 2 ≤ m)
    (Γ : Multigraph V E) (hwidth : pw (cut Γ) ≤ cpw) (Y : Fin (m + 2) → Set V)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (Y i) (Y j))
    (hconnected : ∀ i, Γ.ConnectedOn (Y i))
    (hcross : ∀ P : Γ.Path, P.Between (Y 0) (Y (Fin.last (m + 1))) →
      ∀ i, (range P.vertex ∩ Y i).Nonempty) :
    ∀ (r : ℕ) (P : Fin r → Γ.Path),
      (∀ j, (P j).Between (Y 0) (Y (Fin.last (m + 1)))) →
      (Pairwise fun i j ↦ Disjoint (range (P i).vertex) (range (P j).vertex)) → r ≤ cpw + 1 := by
  sorry

/-! ## Responses in the proof of Theorem 9.10 -/

/-- Theorem 9.10, assertion (R). For every coordinate basis containing the inputs
and missing Q, pinning its physical elements and retaining Q gives the graph of
the response to the specialized potentials. -/
theorem pinnedResponse [Fintype E] [Fintype Θ] [Fintype 𝓘]
    (Ssp : System E Θ) (hfree : Free Ssp) (hinv : TranslationInvariant Ssp)
    (ι : Bits Θ →ₗ[ZMod 2] Bits 𝓘) (honto : Surjective ι)
    (hker : ∀ a, ι a = 0 ↔ ∃ c, ∀ i, a i = c)
    (Q : Set E) (B : Set (E ⊕ 𝓘)) (hB : CoordinateBasis (specializedExterior Ssp ι) B)
    (hinputs : range Sum.inr ⊆ B) (hmiss : Disjoint B (Sum.inl '' Q)) :
    let P : Set E := Sum.inl ⁻¹' B
    (projectTo (pin Ssp (Sum.inl '' P)) Q : Set (Bits (Q ⊕ Θ))) =
      range fun a ↦ Sum.elim (basisResponse Q hB (ι a)) a := by
  sorry

/-- Theorem 9.10, assertion (F). The inputs and the physical elements outside I form a
coordinate basis B₀ of the specialized exterior. Let B be any coordinate basis that contains
all inputs, misses Q and has the same response on Q as B₀. Contract the horizontal edges in B
and delete the vertical edges outside B. Specialize along p, pin the remaining physical elements
of B and project onto Q. The result is the graph of the original chart on Q evaluated at a ∘ p.
For the disk, p collapses the runs. Factor the chart through gap incidence. Differences
across discarded gaps vanish, so the output of Sfin is P' u_J(a) on the retained gaps.
For the apex, p identifies discarded ordinary vertices with the apex. Subtracting the common
apex potential leaves the chart unchanged and gives the spoke differences ι(a), hence
the output of Sfin is 𝒩' ι(a). -/
theorem finalSystemAfterStrip [Fintype E] [Fintype V] [Fintype Θ] [Fintype Θ₁]
    [Fintype R] [Fintype 𝓘] (G : Readings E V) (θ : Θ ↪ V)
    (p : Θ → Θ₁) (hp : Surjective p)
    (ι : Bits Θ₁ →ₗ[ZMod 2] Bits 𝓘) (honto : Surjective ι)
    (hker : ∀ a, ι a = 0 ↔ ∃ c, ∀ i, a i = c)
    (ℛ : Matrix R E (ZMod 2)) (𝒩 : Matrix R Θ (ZMod 2))
    -- G is now the outside graph alone. E lists its physical labels, so the inside edge set is ∅.
    (hpres : Presents (G.exterior ∅ θ) ℛ 𝒩)
    (I Q : Set E) (hI : ColumnBasis ℛ I) (hQ : Q ⊆ I)
    (Eh Ev : Set E) (hedges : Eh ∪ Ev ⊆ G.edges) (hdisj : Disjoint Eh Ev)
    (hoff : Disjoint Q (Eh ∪ Ev)) :
    let Ssp := identify (G.exterior ∅ θ) p
    let X := specializedExterior Ssp ι
    let B₀ : Set (E ⊕ 𝓘) := range Sum.inr ∪ (Sum.inl '' Iᶜ)
    ∃ h₀ : CoordinateBasis X B₀, ∀ (B : Set (E ⊕ 𝓘)) (hB : CoordinateBasis X B),
      range Sum.inr ⊆ B → Disjoint B (Sum.inl '' Q) →
      basisResponse Q hB = basisResponse Q h₀ →
      let P : Set E := Sum.inl ⁻¹' B
      let Fh := P ∩ Eh
      let Fv := Ev \ P
      let U := (Fh ∪ Fv)ᶜ
      -- Pull potentials back from the contracted graph. They agree across every edge of Fh.
      let pull := read (ZMod 2) (G.Γ.imageVertex Fh)
      -- Keep the free readings and the original interface, dropping Fh and Fv from the labels.
      let Sstar := projectTo (LinearMap.range
        ((G.readings G.edges θ).comp (pull.prodMap LinearMap.id))) U
      -- Index the remaining pins by surviving labels in U. No deleted edge belongs to P.
      let remaining : Set U := Subtype.val ⁻¹' (P \ Fh)
      -- Every observation survives by hoff, so q includes Q into U without changing labels.
      let q : Q → U := fun i ↦ ⟨i.val, fun h ↦
        Set.disjoint_left.mp hoff i.property (h.imp And.right And.left)⟩
      let T := chart ℛ 𝒩 I hI
      let Sfin := range fun a : Bits Θ₁ ↦ Sum.elim ((T *ᵥ (a ∘ p)) ∘ Set.inclusion hQ) a
      ((pin (identify Sstar p) (Sum.inl '' remaining)).map
        (read (ZMod 2) (Sum.map q id)) : Set (Bits (Q ⊕ Θ₁))) = Sfin := by
  sorry

end GroupOptimization.DeltaModularIP.DiskAmalgam
