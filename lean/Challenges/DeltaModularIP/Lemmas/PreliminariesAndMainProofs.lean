module

public import Challenges.DeltaModularIP.Shared.Preliminaries

/-!
# Preliminaries, the three tools and proofs of the main theorems (Sections 2–4)

Theorems 1.1–1.3 and A–C have separate statements. The coordinate sets in the mathematical
assertions may have any finite labeling. For algorithms they are numbered from zero.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

/-! ## Preliminaries -/

/-- Equation (2.1) (Duality of projection and section). Orthogonal complementation
exchanges projection and section on the same set of surviving coordinates. -/
theorem dualProjectionSection (L : Submodule K (E → K)) (S : Set E) :
    dual (proj L S) = sect (dual L) S ∧ dual (sect L S) = proj (dual L) S := by
  sorry

/-- Lemma 2.1 (Distances). Both distances satisfy the triangle inequality, contract
under common linear images (including projections) and sections, are invariant under
duality and are subadditive on coordinate direct sums. The sum type makes the two
ground sets disjoint. -/
theorem distances (U V V' : Submodule K (E → K)) (S : Set E) :
    dist U V' ≤ dist U V + dist V V' ∧ dsym U V' ≤ dsym U V + dsym V V' ∧
    (∀ {X : Type} [Fintype X] (ψ : (E → K) →ₗ[K] (X → K)),
      dist (U.map ψ) (V.map ψ) ≤ dist U V ∧ dsym (U.map ψ) (V.map ψ) ≤ dsym U V) ∧
    dist (proj U S) (proj V S) ≤ dist U V ∧ dsym (proj U S) (proj V S) ≤ dsym U V ∧
    dist (sect U S) (sect V S) ≤ dist U V ∧ dsym (sect U S) (sect V S) ≤ dsym U V ∧
    dist (dual U) (dual V) = dist U V ∧ dsym (dual U) (dual V) = dsym U V ∧
    ∀ {E' : Type} [Fintype E'] (U₁ V₁ : Submodule K (E' → K)),
      dist (directSum U U₁) (directSum V V₁) ≤ dist U V + dist U₁ V₁ ∧
      dsym (directSum U U₁) (directSum V V₁) ≤ dsym U V + dsym U₁ V₁ := by
  sorry

/-- Lemma 2.2 (Regular spaces). Regularity is closed under duality, projection
and section. Distance to regularity is invariant under duality, cannot increase
under either coordinate operation, and changes by at most the distance moved. -/
theorem regularSpaces (V V' : BinarySpace E) (S : Set E) :
    (Regular V → Regular (dual V) ∧ Regular (proj V S) ∧ Regular (sect V S)) ∧
    dreg (dual V) = dreg V ∧ dreg (proj V S) ≤ dreg V ∧ dreg (sect V S) ≤ dreg V ∧
    |(dreg V : ℤ) - dreg V'| ≤ (dist V V' : ℤ) := by
  sorry

/-- Lemma 2.3 (Lattice bases and duality). Every lattice basis extends to one of
the full integer lattice and its maximal minors are already normalized. Complementary
minors have equal magnitudes, μ is dual invariant and bounds circuit entries, and
binary reduction commutes with duality. The two summands of the equivalence enumerate
the complementary sets, in arbitrary orders. -/
theorem latticeBasesAndDuality (L : RationalSpace E) :
    (∀ {k : ℕ} (b : Basis (Fin k) ℤ (lattice L)),
      let Φ : Matrix E (Fin k) ℤ := Matrix.of fun i j ↦ (b j).val i
      (∃ (a : ℕ) (B : Basis (Fin k ⊕ Fin a) ℤ (lattice (⊤ : RationalSpace E))),
        ∀ i, (B (.inl i)).val = (b i).val) ∧
      content Φᵀ = 1 ∧ (∀ J, π Φ J = (Φ.submatrix J id).det) ∧
      μ L = Finset.univ.sup (magnitude Φᵀ)) ∧
    (∀ {k l : ℕ} (Φ : Matrix E (Fin k) ℤ) (Ψ : Matrix E (Fin l) ℤ),
      IntegralBasis Φ L → IntegralBasis Ψ (dual L) → ∀ e : (Fin k ⊕ Fin l) ≃ E,
      (π Ψ (e ∘ Sum.inr)).natAbs = (π Φ (e ∘ Sum.inl)).natAbs) ∧
    μ (dual L) = μ L ∧
    (∀ c, Circuit L c → ∀ i, (c i).natAbs ≤ μ L) ∧
    bin (dual L) = dual (bin L) := by
  sorry

/-! ## Bases and minors -/

/-- Lemma 2.4 (Charts and small bases). Replacing row i by j in its original
position gives the signed minor ratio for a chart entry. Scaling by π(I) yields
small integral entries, and each column lies on a circuit line. For fixed D, compute
both a small basis and small equations from either presentation in strongly polynomial time. -/
theorem chartsAndSmallBases :
    (∀ {E : Type} [Fintype E] {s : ℕ} (L : RationalSpace E) (Φ : Matrix E (Fin s) ℤ)
      (I : Fin s ↪ E), IntegralBasis Φ L → BasisSet L (Set.range I) →
      ∃ ΦI, Chart L I ΦI ∧
        (∀ i j, ΦI j i = (π Φ (Function.update (⇑I) i j) : ℚ) / π Φ I) ∧
        (∃ A : Matrix E (Fin s) ℤ, overQ A = (π Φ I : ℚ) • ΦI ∧ EntriesAtMost A (μ L)) ∧
        ∀ i, ∃ c, Circuit L c ∧ ∃ a : ℚ, ΦI.col i = a • fun j ↦ (c j : ℚ)) ∧
    ∀ D : ℕ, 1 ≤ D → ∃ (q : Program) (d e : ℕ),
      ∀ {n p : ℕ} (L : RationalSpace (Fin n)) (A : Presentation n p),
      A.Describes L → μ L ≤ D →
      -- A system with no equation rows still specifies the number of columns.
      StrongRun q d e (n + p) (.pair (.idx n) A.input) fun out ↦
        ∃ (k m : ℕ) (Φ : Matrix (Fin n) (Fin k) ℤ) (Q : Matrix (Fin m) (Fin n) ℤ),
          out = .pair (.integerMatrix Φ) (.integerMatrix Q) ∧
          IntegralBasis Φ L ∧ kernel Q = L ∧ EntriesAtMost Φ D ∧ EntriesAtMost Q D := by
  sorry

/-- Lemma 2.5 (Projections, sections and reduction modulo a prime). The projected
lattice index enters the product bound. Reduction preserves dimension and any chart
with denominators prime to p reduces to a basis. A single bit-polynomial algorithm
finds a suitable basis set, with p supplied as an integer register. The rank loss
controls divisibility of the index and equals both codimensions. Positivity of
the index rules out the infinite-index convention. -/
theorem projectionsSectionsAndReduction :
    (∀ {E : Type} [Fintype E] (L : RationalSpace E) (X : Set E),
      0 < projectionIndex L X ∧ projectionIndex L X * μ (proj L X) * μ (sect L Xᶜ) ≤ μ L ∧
      (∀ {E' : Type} [Fintype E'] (L' : RationalSpace E'), CoordinateMinor L L' → μ L' ≤ μ L) ∧
      ∀ (p : ℕ) [Fact p.Prime],
        finrank (ZMod p) (reduction p L) = finrank ℚ L ∧
        (∃ I : Fin (finrank ℚ L) ↪ E, PrimeChart p L I) ∧
        (∀ {s : ℕ} (I : Fin s ↪ E) (Φ : Matrix E (Fin s) ℚ),
          Chart L I Φ → PrimeToDenominators p Φ →
          let A := Φ.map (reduceRat p)
          LinearIndependent (ZMod p) A.col ∧
            Submodule.span (ZMod p) (Set.range A.col) = reduction p L) ∧
        let ρ := finrank ℚ (proj L X)
        let ρp := finrank (ZMod p) (proj (reduction p L) X)
        let loss := ρ - ρp
        p ^ loss ∣ projectionIndex L X ∧ ρp ≤ ρ ∧ loss ≤ Nat.log p (μ L) ∧
        proj (reduction p L) X ≤ reduction p (proj L X) ∧
        finrank (ZMod p) (reduction p (proj L X)) - ρp = loss ∧
        reduction p (sect L Xᶜ) ≤ sect (reduction p L) Xᶜ ∧
        finrank (ZMod p) (sect (reduction p L) Xᶜ) -
          finrank (ZMod p) (reduction p (sect L Xᶜ)) = loss) ∧
    ∃ (q : Program) (d e : ℕ), ∀ {n s : ℕ} (L : RationalSpace (Fin n))
      (Φ : Matrix (Fin n) (Fin s) ℤ) (p : ℕ), IntegralBasis Φ L → p.Prime →
      BitRun q d e (n + s) (.pair (.integerMatrix Φ) (.rat p)) fun out ↦
        ∃ I : Fin s ↪ Fin n, PrimeChart p L I ∧ out = .vec s fun i ↦ .idx (I i).val := by
  sorry

/-- Lemma 2.6 (Intersections and sums). The sum of the two lattices has finite
index in the lattice of the sum. This index times either maximal-minor ratio is
bounded by the binomial factor times the product of the original ratios.
A subgroup index of zero would denote infinite index. -/
theorem intersectionsAndSums (L U : RationalSpace E) :
    let a := finrank ℚ L - finrank ℚ ↥(L ⊓ U)
    let b := finrank ℚ U - finrank ℚ ↥(L ⊓ U)
    0 < sumIndex L U ∧
    sumIndex L U * max (μ (L ⊓ U)) (μ (L ⊔ U)) ≤ Nat.choose (a + b) a * μ L * μ U := by
  sorry

/-- Lemma 2.7 (Lattice bases and equations with small entries). Extend a lattice
basis by small vectors, with a sharper bound from zero, and cut out a subspace by
small equations inducing a surjection on lattices and the stated congruence test.
Taking Z = U covers any subspace of R. For fixed D bounding both ratios, compute the
new columns and F in strongly polynomial time from integral bases of U and R alone. -/
theorem latticeBasesAndSmallEquations :
    (∀ {E : Type} [Fintype E] (U R : RationalSpace E), U ≤ R →
      (∃ Y, SmallExtension U R Y) ∧ (∃ F, SmallEquations U R F)) ∧
    ∀ D : ℕ, 1 ≤ D → ∃ (q : Program) (d e : ℕ),
      ∀ {n r s : ℕ} (U R : RationalSpace (Fin n))
        (Φ : Matrix (Fin n) (Fin r) ℤ) (Ψ : Matrix (Fin n) (Fin s) ℤ),
        U ≤ R → IntegralBasis Φ U → IntegralBasis Ψ R → μ U ≤ D → μ R ≤ D →
        StrongRun q d e (n + r + s) (.pair (.integerMatrix Φ) (.integerMatrix Ψ)) fun out ↦
          ∃ Y F, SmallExtension U R Y ∧ SmallEquations U R F ∧
            out = .pair (.integerMatrix Y) (.integerMatrix F) := by
  sorry

/-- Equation (2.2) (Labeled box problem). A maximizing answer is an integral
point of the translate in the given intervals with label r, maximizing pᵀy
among exactly those points. -/
theorem labeledBoxProblem (L : RationalSpace (Fin n)) (B : Box n) (y : Fin n → ℤ) :
    B.Correct L (.optimal y) ↔
      let feasible := fun z : Fin n → ℤ ↦
        (fun i ↦ (z i : ℚ) - B.y₀.val i) ∈ L ∧ IP.Within B.lower B.upper z ∧
          ∑ i, z i • B.labels.γ i = B.labels.r
      feasible y ∧ ∀ z, feasible z → B.profit ⬝ᵥ z ≤ B.profit ⬝ᵥ y := by
  sorry

/-! ## Proximity and narrow boxes -/

/-- Lemma 2.8 (Narrow boxes). At fixed bounds D on μ and g on the group order,
reject infeasibility or narrow the box in strongly polynomial time. The subbox
preserves feasibility and optimality, with a saved direction if profit is reset. -/
theorem narrowBoxes (D g : ℕ) (hD : 1 ≤ D) (hg : 1 ≤ g) :
    ∃ (q : Program) (d e : ℕ), ∀ {n r : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n r) (B : Box n), A.Describes L → μ L ≤ D → B.labels.m ≤ g →
      StrongRun q d e (n + r) (B.problemInput A)
        (B.Narrowed L (2 * (finrank ℚ L + g - 1) * D)) := by
  sorry

/-- Lemma 2.9 (Narrow boxes from a circuit bound). For each optimum of the
relaxation there is a nearby labeled optimum whenever a labeled optimum exists.
For fixed g, narrowing takes polynomially many operations in the dimensions and c∞.
Register lengths are polynomial in the input encoding length, counting c∞ in binary. -/
theorem narrowBoxesFromCircuitBound (g : ℕ) (hg : 1 ≤ g) :
    (∀ {n : ℕ} (L : RationalSpace (Fin n)) (B : Box n) (cInf : ℕ),
      1 ≤ cInf → (∀ c, Circuit L c → ∀ i, (c i).natAbs ≤ cInf) → B.labels.m ≤ g →
      (∃ y, B.Correct L (.optimal y)) → ∀ x : Fin n → ℝ, B.Relaxation L x →
      (∀ z, B.Relaxation L z → (fun i ↦ (B.profit i : ℝ)) ⬝ᵥ z ≤
        (fun i ↦ (B.profit i : ℝ)) ⬝ᵥ x) →
      ∃ y, B.Correct L (.optimal y) ∧
        ∀ i, |(y i : ℝ) - x i| ≤ (((finrank ℚ L + g - 1) * cInf : ℕ) : ℝ)) ∧
    ∃ (q : Program) (d e : ℕ), ∀ {n r : ℕ} (L : RationalSpace (Fin n))
      (A : Presentation n r) (B : Box n) (cInf : ℕ),
      A.Describes L → 1 ≤ cInf → (∀ c, Circuit L c → ∀ i, (c i).natAbs ≤ cInf) →
      B.labels.m ≤ g → B.CircuitNarrowing L q d e g cInf A := by
  sorry

/-! ## The three tools

Corollary 3.2 uses the guarantees of `Approximation` at `K = K_D`. In Theorem B(i) the bounds
concern the distance, the spectrum and μ. The same factors F present R in (ii) and determine
the disjoint union of link graphs in (iii).

Theorem B and Corollary 3.2 return the same factor list `F.output` that Lemma 3.3 reads.
For each vertex, `TerminalList.input` stores two bits, presence and negative sign. The pairs
are `(false, false)` for absence, `(true, false)` for a positive terminal and `(true, true)`
for a negative terminal.
-/

/-- Corollary 3.2 (Spaces of bounded μ near TU blocks coupled through a signed graph).
Using the constants of Theorems A and B, construct in strongly polynomial time an
explicit approximation satisfying all three conclusions of Theorem B with K = K_D. -/
theorem nearSignedBlocks (D C cB : ℕ) (hD : 1 ≤ D) (hA : RegularBound D C)
    (hcB : 0 < cB) (hB : ApproximationBound cB) :
    let KD := cB * (C + Nat.log 2 D)
    ∃ (q : Program) (d e : ℕ), ∀ {n s : ℕ} (L : RationalSpace (Fin n))
      (Φ : Matrix (Fin n) (Fin s) ℤ), IntegralBasis Φ L → μ L ≤ D →
      StrongRun q d e (n + s) (.integerMatrix Φ) (Approximation L KD) := by
  sorry

/-- Lemma 3.3 (Interface). Convert an edge-form presentation to independent systems for the
row and kernel parts in strongly polynomial time. The proof uses just the ratio and packing
bounds of Theorem B. The two systems together admit at most K disjoint unbalanced cycles,
and each space has μ at most 2^K. With sparse output records the proof also gives a linear
bound on elementary operations. Word charges and register widths are polynomially bounded. -/
theorem interface :
    ∃ (program : Program) (c d e : ℕ), ∀ {n : ℕ} (R : RationalSpace (Fin n))
      (F : EdgeSum n) (K : ℕ), μ R ≤ 2^K → F.Presents R → F.links.PackingAtMost K →
      StrongRun program d e (Interface.inputSize F) F.output fun out ↦
        (∃ t, Interface.Operations program (start F.output) t out ∧
          t ≤ c * (Interface.inputSize F + 1)) ∧ Interface.Output F R K out := by
  sorry

/-! ## Spaces along a tree -/

/-- Lemma 4.1 (Interface table rule). For at most three parts, any best table of kept
concatenations is an interface table of S. Finite best child tables suffice even with infinite
endpoints. One program handles every child ordering with one completion test per choice. -/
theorem interfaceTableRule :
    ∃ (p : Interface.TableProgram) (d e : ℕ), ∀ {n r k : ℕ} (L : RationalSpace (Fin n))
      (B : Box n) (Q : Matrix (Fin r) (Fin n) ℤ) (S : Set (Fin n))
      (parts : Fin k → Set (Fin n)) (T : Fin k → Finset (Fin n → ℤ)),
      kernel Q = L → r ≤ n → k ≤ 3 →
      (Pairwise fun i j ↦ Disjoint (parts i) (parts j)) → (⋃ j, parts j) = S →
      (∀ j, Interface.Best Q B (Interface.Points B L (parts j)) (T j)) →
      let kept := Interface.Kept Q B S T
      (∃ table, Interface.Best Q B kept table) ∧
      (∀ table, Interface.Best Q B kept table →
        Interface.Best Q B (Interface.Points B L S) table) ∧
      ∀ order, Interface.TableRun Q B p d e S parts T order := by
  sorry

/-- Lemma 4.2 (Counting interface values). Select rows before the translate, entry bound or box.
The bound counts values and systems tried. At connectivity zero the empty tuple costs one solve.
The kernel on the projection is the section, so the rank equals the row count `conn L S`.
Every rational right-hand side is attained on the projected translate, ruling out failure.
Each solve gives a translate of the section in one fiber. Every fiber meeting the box in an
integral point occurs in full. Register lengths are polynomial in the original input length. -/
theorem countingInterfaceValues :
    ∃ (pick enumerate solve : Program) (d e : ℕ),
    ∀ {E : Type} [Fintype E] {n m r s : ℕ} (L : RationalSpace E)
      (Q : Matrix (Fin r) E ℤ) (S : Set E) (Q' : Matrix (Fin s) S ℤ)
      (coord : Fin n ≃ E) (col : Fin m ≃ S),
      kernel Q = L → r ≤ Fintype.card E → kernel Q' ⊓ proj L S = sect L S →
      ∃ I : Fin (conn L S) ↪ Fin s,
        let A := Q'.submatrix I id
        kernel A ⊓ proj L S = sect L S ∧
        ∀ (y₀ : E → ℚ) (cEq : ℝ), 0 ≤ cEq → (∀ i j, |(Q' i j : ℝ)| ≤ cEq) →
        ∀ (ℓ u : S → ℤ) (W : ℕ), ℓ ≤ u → (∀ i, u i - ℓ i ≤ (W : ℤ)) →
        let bound := (1 + Fintype.card E * cEq * W) ^ conn L S
        let values := Interface.values L y₀ S Q ℓ u
        let tuples := Interface.tuples S A ℓ u
        let systems := Interface.solutions L y₀ S A
        values.Finite ∧ (values.ncard : ℝ) ≤ bound ∧ (tuples.card : ℝ) ≤ bound ∧
        (∀ τ ∈ tuples, (systems τ).Nonempty →
          ∃ x : S → ℚ, systems τ = {y | y - x ∈ sect L S} ∧
            ∃ ξ, systems τ ⊆ Interface.fiber L y₀ S Q ξ) ∧
        (∀ ξ ∈ values, ∃ τ ∈ tuples,
          systems τ = Interface.fiber L y₀ S Q (fun i ↦ (ξ i : ℚ))) ∧
        ∀ y : IP.Fractions n, y.val = y₀ ∘ coord →
          Interface.ListingRun pick enumerate solve d e Q Q' coord col I y ℓ u tuples systems := by
  sorry

end GroupOptimization.DeltaModularIP
