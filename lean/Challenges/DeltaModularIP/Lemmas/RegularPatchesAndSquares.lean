module

public import Challenges.DeltaModularIP.Shared.RegularPatches

/-!
# Regular patches and the regular square (Appendix D.3–D.5)

In Definition 8.1 and Lemma D.3, `OrientedGraph` is `Disk.Graph`, with distinct labels for
parallel edges. The hypothesis `hV : Attached H T P V` includes connectivity of the underlying
undirected graph, the zero-sum law for `P` and the equations on edge and reading vectors.
`Disk.Attached` packages the same zero-sum law in `Disk.Readings`.
`PartDecomposition` expresses `Disk.Parts` using `Setoid.IsPartition`. In Lemma D.7, `ratios`
equals `Disk.ratios` since a vector with a nonzero denominator spans its one-dimensional minor.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.RegularPatches

open Function Matrix
open scoped Classical

/-! ## Sparse readings at separated vertices -/

/-- Lemma D.1 (Extraction). From sufficiently many distinct rows over at most ω scalars, extract
s rows and disjoint column pairs whose differences give η times the identity for a common η ≠ 0.
The two Boolean values select the two columns of each pair. -/
theorem regularPatchExtraction (ω s : ℕ) (hω : 2 ≤ ω) (hs : 1 ≤ s) :
    ∃ r₁ : ℕ, ∀ (𝕜 I F : Type) [Field 𝕜] [Fintype I] [Fintype F] (M : Matrix I F 𝕜),
      (Set.range (fun ij : I × F ↦ M ij.1 ij.2)).ncard ≤ ω → r₁ ≤ (Set.range M.row).ncard →
      ∃ (ρ : Fin s ↪ I) (c : Fin s × Bool ↪ F) (η : 𝕜), η ≠ 0 ∧
        ∀ l j, M (ρ l) (c (j, false)) - M (ρ l) (c (j, true)) = if l = j then η else 0 := by
  sorry

/-- Lemma D.2 (Switching sites). For up to h deep, separated sites, one partition of the complement
works for every subset sent to `B₀`. The rest join their assigned branches. All sets stay connected
and each branch has an edge to the ground. For ℓ > 0, `B 0` is the paper's first branch `B₁`. -/
theorem switchingSites (h : ℕ) (hh : 1 ≤ h) :
    ∃ cSw : ℕ, 1 ≤ cSw ∧ ∀ n : ℕ, 1 ≤ n → ∀ (sites : Set (Grid n)),
      sites.ncard ≤ h → (∀ u ∈ sites, cSw ≤ depth u) →
      sites.Pairwise (fun u v ↦ cSw ≤ gridDist u v) →
      ∀ (ℓ : ℕ) (ϑ : sites → Fin ℓ), Surjective ϑ →
        ∃ (B₀ : Set (Grid n)) (B : Fin ℓ → Set (Grid n)),
          B₀ ∪ (⋃ j, B j) = sitesᶜ ∧ Disjoint B₀ (⋃ j, B j) ∧
          Pairwise (fun j k ↦ Disjoint (B j) (B k)) ∧
          ∀ S ⊆ sites,
            let ground := B₀ ∪ S
            let branch := fun j ↦ B j ∪ ((Subtype.val '' (ϑ ⁻¹' {j})) \ S)
            ((grid n).induce ground).Connected ∧
            ∀ j, ((grid n).induce (branch j)).Connected ∧ Joined (grid n) (branch j) ground := by
  sorry

/-! ## Regular patches -/

/-- Lemma D.3 (Readings under pins). Pinning to a basis gives unit preimage readings. Deleting Y
gives P′(z|Yᶜ) = Pz for z ∈ T with z|Y = 0. ψ maps V⊥ = {(x,z) | z ∈ T, ∇ᵀx = −Pz} onto the chart's
row space. (∇a,w) ∈ V iff every part's equations hold. For each a, solve each part independently. -/
theorem readingsUnderPins {U E F 𝕜 : Type} [Field 𝕜] [Fintype U] [Fintype E] [Fintype F]
    (H : OrientedGraph U E) (T : Submodule 𝕜 (F → 𝕜))
    (P : T →ₗ[𝕜] (U → 𝕜)) (V : Submodule 𝕜 (E ⊕ F → 𝕜)) (hV : Attached H T P V) :
    (∀ (B : Set F), CoordinateBasis T B → ∀ z : B → T, UnitPreimages z →
      pinOutside V B = X H (Matrix.of fun i ↦ P (z i))) ∧
    (∀ Y : Set F,
      let T_Y := {z : T | ∀ i ∈ Y, z.val i = 0}
      let restrict := fun (z : T) (i : ↥(Yᶜ)) ↦ z.val i
      Set.InjOn restrict T_Y ∧
      ∃ P' : (sect T Yᶜ) →ₗ[𝕜] (U → 𝕜),
        (∀ z ∈ T_Y, ∃ z' : sect T Yᶜ, z'.val = restrict z ∧ P' z' = P z) ∧
        Attached H (sect T Yᶜ) P' (onPositions V Yᶜ)) ∧
    ((∀ x z, Sum.elim x z ∈ dual V ↔
        ∃ hz : z ∈ T, (LinearMap.toMatrix' (gradient 𝕜 H)).transpose *ᵥ x = -P ⟨z, hz⟩) ∧
      ψ H '' (dual V : Set (E ⊕ F → 𝕜)) = Set.range (fun z : T ↦ Sum.elim z.val (P z))) ∧
    (∀ parts, PartDecomposition T parts →
      (∀ a w, Sum.elim (gradient 𝕜 H a) w ∈ V ↔
        ∀ Q ∈ parts, ∀ z : T, support z.val ⊆ Q →
          (fun i : Q ↦ w i) ⬝ᵥ (fun i ↦ z.val i) = a ⬝ᵥ P z) ∧
      ∀ a, ∀ Q ∈ parts, ∃ w : Q → 𝕜, ∀ z : T, support z.val ⊆ Q →
        w ⬝ᵥ (fun i ↦ z.val i) = a ⬝ᵥ P z) := by
  sorry

/-- Lemma D.4 (Connectivity of walls). The minimum degree of the elementary wall is
at least two and deleting any one edge leaves a connected graph. -/
theorem connectivityOfWalls (r : ℕ) (hr : 2 ≤ r) :
    (∀ u, 2 ≤ (wall r).graph.degree u) ∧
    ∀ e ∈ (wall r).graph.edgeSet, ((wall r).graph.deleteEdges {e}).Connected := by
  sorry

/-- Lemma D.5 (Contraction to a grid). Pinning and projecting contract connected blocks.
Summing each block's reading columns preserves zero row sums. Even for ν = 1, kept steps lift
an admissible family to the subdivided wall and give a grid partition under full coverage. -/
theorem contractionToGrid :
    (∀ (𝕜 U E I : Type) [Field 𝕜] [Fintype U] [Fintype E] [Fintype I]
      (H : OrientedGraph U E), H.graph.Connected → ∀ N : Matrix I U 𝕜,
      (∀ i, ∑ u, N i u = 0) → ∀ ν : ℕ, 2 ≤ ν → ∀ B : Grid ν → Set U,
      GridPartition H.graph B → ∃ rev : GridEdge ν → Bool,
        let G := orient (gridSteps ν ν) rev
        CoordinateMinor (X H N) (X G (contracted N B)) ∧
        (∀ i, ∑ g, contracted N B i g = 0) ∧ ContractToGrid H N B G) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ (d : WallEdge r → ℕ) (ν : ℕ), 1 ≤ ν →
      ∀ R : Grid ν → Set (WallVertex r), Admissible (wall r).graph R → ∀ k : Kept d,
        let B := lifted R k
        (∀ g, ((subdivision d).graph.induce (B g)).Connected) ∧
        (∀ g h, (grid ν).Adj g h → Joined (subdivision d).graph (B g) (B h)) ∧
        ((⋃ g, R g) = Set.univ → GridPartition (subdivision d).graph B)) := by
  sorry

/-- Lemma D.6 (Switches). If both families cover every wall vertex at distance one from σ,
two choices of families and incident kept steps move just the chosen owned vertex v.
The measured index is one of the two indices of σ. -/
theorem switches {r ν : ℕ} (hr : 2 ≤ r) (hν : 1 ≤ ν) (d : WallEdge r → ℕ)
    (σ : WallVertex r) (s : Switch ν σ)
    (hcover : ∀ b u, wallDist u σ = 1 → u ∈ ⋃ g, s.family b g)
    (v : Vertex d) (hv : owner d v = σ) (fixed : Kept d) :
    ∃ C : Choices ν d, Moves s v fixed C := by
  sorry

/-- Equation (D.1) (Contracted readings at measured blocks). Combining the separated switches
gives admissible blocks covering the same vertices of the subdivided wall for every ξ. If their
images under ι, enlarged by fixed sets, form a grid partition of Ĥ for every ξ, the measured
column at σ is a constant independent of ξ plus ξ_σ times the column of N at ι (v σ). -/
theorem patchMove {r ν : ℕ} (hr : 2 ≤ r) (hν : 2 ≤ ν)
    (d : WallEdge r → ℕ) (R : Grid ν → Set (WallVertex r)) (hR : Admissible (wall r).graph R)
    (sites : Set (WallVertex r)) (s : ∀ σ : sites, Switch ν σ.val)
    (hsep : SeparatedSwitches R sites s) (v : sites → Vertex d)
    (hv : ∀ σ, owner d (v σ) = σ.val) (fixed : Kept d) (C : sites → Choices ν d)
    (hC : ∀ σ, Moves (s σ) (v σ) fixed (C σ)) :
    ∃ B : (sites → Bool) → Grid ν → Set (Vertex d),
      (∀ ξ, Combined R s fixed C ξ (B ξ) ∧ Admissible (subdivision d).graph (B ξ) ∧
        (⋃ g, B ξ g) = ⋃ g, lifted R fixed g) ∧
      ∀ {U E I 𝕜 : Type} [Field 𝕜] [Fintype U] [Fintype E] [Fintype I]
        (H : OrientedGraph U E) (hH : H.graph.Connected)
        (ι : Vertex d → U) (hι : Set.InjOn ι (⋃ g, lifted R fixed g))
        (extra : Grid ν → Set U)
        (hpartition : ∀ ξ, GridPartition H.graph (fun g ↦ ι '' B ξ g ∪ extra g))
        (N : Matrix I U 𝕜) (hN : ∀ i, ∑ u, N i u = 0),
        ∃ c : sites → I → 𝕜, ∀ (ξ : sites → Bool) (σ : sites),
          let A := contracted N (fun g ↦ ι '' B ξ g ∪ extra g)
          A.col (C σ).measured = c σ + (if ξ σ then (1 : 𝕜) else 0) • N.col (ι (v σ)) := by
  sorry

/-- Lemma D.7 (Rational minors). Project to X and take the section on Y ⊆ X. The bound
on μ persists and binary reduction costs at most 2c in distance. No orientation of K_{p+8c}
occurs as a gradient minor, and all lines together give at most 2D²+1 signed ratios. -/
theorem rationalMinors {E : Type} [Fintype E] (D p : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p)
    (L : RationalSpace E) (hL : μ L ≤ D) (hK : ¬ HasCliqueMinor (bin L) p) :
    let c := Nat.log 2 D
    (∀ (X : Set E) (Y : Set X),
      let L' := sect (proj L X) Y
      let V' := sect (proj (bin L) X) Y
      μ L' ≤ D ∧ dist (bin L') V' ≤ 2 * c) ∧
    ¬ HasCliqueMinor L (p + 8 * c) ∧ (ratios L).encard ≤ ↑(2 * D ^ 2 + 1 : ℕ) := by
  sorry

/-- Lemma D.8 (Exposed vectors). For a binary row basis with identity positions B and
connected row graph, two nonzero functionals are both one on a vector z whose support
carries only zero and z in T. -/
theorem exposedVectors {F : Type} [Fintype F] (T : BinarySpace F) (B : Set F)
    (hB : CoordinateBasis T B) (rows : B → T) (hrows : UnitPreimages rows)
    (hconn : (rowGraph rows).Connected)
    (θ θ' : T →ₗ[ZMod 2] ZMod 2) (hθ : θ ≠ 0) (hθ' : θ' ≠ 0) :
    ∃ z : T, θ z = 1 ∧ θ' z = 1 ∧
      ∀ y : T, support y.val ⊆ support z.val → y = 0 ∨ y = z := by
  sorry

/-! ## The regular square -/

/-- Lemma D.9 (Moving one wall vertex). For the constants fixed in Section D.5 and
sufficiently large r, the nonexempt separated sites of at most two colors have separated
measured grid vertices, deep for central sites. For every binary N with even rows and
every ξ, the grid minor X_A of X_N keeps each reading at its original label. The rows of A
are even, and the column at g_σ is c_σ + ξ_σ N[·,v_σ] with c independent of ξ. -/
theorem movingOneWallVertex (D p : ℕ) (hD : 2 ≤ D) (hp : 5 ≤ p) (cSep k : ℕ)
    -- Lemma 8.4 gives a correction of rank at most k on the separated set Π. If Π is deep,
    -- each corrected row has weight at most one. For Π = S ⊔ S′ with S deep,
    -- a correction of rank at most k leaves no row meeting both sides.
    (hsep : BinarySparseConstants p (Nat.log 2 D) cSep k) :
    ∃ r₀ : ℕ, ∀ r : ℕ, max 4 r₀ ≤ r →
      ∀ (d : WallEdge r → ℕ) (sites : Set (WallVertex r)),
        (∀ σ ∈ sites, ¬ Exempt σ) → (color cSep '' sites).ncard ≤ 2 →
        sites.Pairwise (fun σ τ ↦ cFar cSep ≤ wallDist σ τ) →
        ∀ v : sites → Vertex d, (∀ σ, owner d (v σ) = σ.val) →
          let ν := r / 100
          ∃ g : sites → Grid ν,
            Pairwise (fun σ τ ↦ cSep ≤ gridDist (g σ) (g τ)) ∧
            (∀ σ, NearCenter σ.val → cSep ≤ depth (g σ)) ∧
            ∀ (I : Type) [Fintype I] (N : Matrix I (Vertex d) (ZMod 2)),
              (∀ i, ∑ u, N i u = 0) → ∃ c : sites → I → ZMod 2, ∀ ξ : sites → ZMod 2,
                ∃ (A : Matrix I (Grid ν) (ZMod 2)) (rev : GridEdge ν → Bool),
                  -- The section pins Y to zero. Every reading .inr i survives at its own label.
                  -- By injectivity, f sends the grid edges .inl e to distinct surviving wall steps.
                  (∃ (Y : Set (Step d ⊕ I)) (f : GridEdge ν ⊕ I ↪ ↥(Yᶜ)),
                    (∀ i, (f (.inr i)).val = .inr i) ∧
                    (sect (X (subdivision d) N) Yᶜ).map (read (ZMod 2) f) =
                      X (orient (gridSteps ν ν) rev) A) ∧
                  (∀ i, ∑ g, A i g = 0) ∧
                  ∀ σ, A.col (g σ) = c σ + ξ σ • N.col (v σ) := by
  sorry

end GroupOptimization.DeltaModularIP.RegularPatches
