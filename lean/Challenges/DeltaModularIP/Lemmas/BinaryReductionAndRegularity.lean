module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Regularity
public import Challenges.DeltaModularIP.Shared.ReadoutBounds
public import Challenges.DeltaModularIP.Shared.Reduction
public import Challenges.DeltaModularIP.Shared.SumTrees

/-!
# Arithmetic of the binary reduction and distance to regularity (Sections 5 and 6)

`BinaryStructure` defines layers (5.1), spread, signed rank drop, branch-width and 6.9(1)–(3).
For 6.9(4), `CompressionRound` fixes one edit bound `b` across the sequence in Theorem 6.11(2).
In Lemma 6.7 and Theorem 6.8, `ReadoutRelation E O` abbreviates `GraphicReadouts.Relation E O`.
As in Appendix B.4, a display gives its graph on physical and output coordinates tagged by `E ⊕ O`.
Pair generation, evenness, pinned distances and the witness dimension t use the definitions
of `GraphicReadouts` from Appendix B.4.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine BinaryReduction
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned

variable {E : Type} [Fintype E]

/-- Lemma 5.2 (Basic properties). Regularity is closed under direct sums, coordinate
minors and orthogonal complements.
Both distances contract under intersection and linear images and are dual invariant
metrics. Distance to regularity, connectivity and layer number are dual invariant and
minor monotone. The layer counts across a projection and opposite section add to at
most the original count. The preimage of X gives its cut on the surviving labels. -/
theorem basicProperties (V V' V'' : BinarySpace E) (X : Set E) :
    (Regular V → (∀ {F : Type} [Fintype F] (U : BinarySpace F), Regular U →
        Regular (directSum V U)) ∧
      (∀ {F : Type} [Fintype F] (U : BinarySpace F), CoordinateMinor V U → Regular U) ∧
      Regular (dual V)) ∧
    ((∀ W, dist (V ⊓ W) (V' ⊓ W) ≤ dist V V' ∧ dsym (V ⊓ W) (V' ⊓ W) ≤ dsym V V') ∧
      dist V V'' ≤ dist V V' + dist V' V'' ∧ dsym V V'' ≤ dsym V V' + dsym V' V'' ∧
      dist (dual V) (dual V') = dist V V' ∧ dsym (dual V) (dual V') = dsym V V' ∧
      ∀ {F : Type} [Fintype F] (f : (E → ZMod 2) →ₗ[ZMod 2] (F → ZMod 2)),
        dist (V.map f) (V'.map f) ≤ dist V V' ∧ dsym (V.map f) (V'.map f) ≤ dsym V V') ∧
    (dreg (dual V) = dreg V ∧
      ∀ {F : Type} [Fintype F] (U : BinarySpace F), CoordinateMinor V U → dreg U ≤ dreg V) ∧
    (conn (dual V) X = conn V X ∧
      ∀ {F : Type} [Fintype F] (Y : Set E) (f : F ↪ ↥(Yᶜ)),
        conn ((sect V Yᶜ).map (read (ZMod 2) f)) ((Subtype.val ∘ f) ⁻¹' X) ≤ conn V X) ∧
    (layers (dual V) = layers V ∧
      (∀ {F : Type} [Fintype F] (U : BinarySpace F), CoordinateMinor V U → layers U ≤ layers V) ∧
      layers (proj V X) + layers (sect V Xᶜ) ≤ layers V) := by
  sorry

/-- Theorem 5.3 (Reduction and duality). `Mᵀ` puts the paper's row basis in columns for
`LatticeBasis` and `Lift`. Reduction gives a binary basis of the same dimension and commutes with
duality. Duality preserves μ and spread. Zero spread (in particular if μ = 1) implies regularity. -/
theorem reductionAndDuality (L : RationalSpace E) :
    (∀ {r : ℕ} (M : Matrix (Fin r) E ℤ), LatticeBasis Mᵀ L → Lift 2 Mᵀ (bin L)) ∧
    finrank (ZMod 2) (bin L) = finrank ℚ L ∧ bin (dual L) = dual (bin L) ∧
    μ (dual L) = μ L ∧ spread (dual L) = spread L ∧
    (spread L = 0 → Regular (bin L)) ∧ (μ L = 1 → spread L = 0 ∧ Regular (bin L)) := by
  sorry

/-- Lemma 5.4 (Drop inequality). The nonnegative projection rank drop and the two
spreads fit inside the original spread. Connectivity drops by at most twice the spread.
Both differences are signed. -/
theorem dropInequality (L : RationalSpace E) (S : Set E) :
    0 ≤ rankDrop L S ∧
    (spread (proj L S) : ℤ) + spread (sect L Sᶜ) + rankDrop L S ≤ spread L ∧
    0 ≤ (conn L S : ℤ) - conn (bin L) S ∧ (conn L S : ℤ) - conn (bin L) S ≤ 2 * spread L := by
  sorry

/-- Lemma 5.5 (Lipschitz bound). The change in layer number is at most the symmetric
distance, hence at most twice the distance. This bounds layers by twice dreg and
gives the ceiling of m/2 as a lower bound for m copies of the Fano plane. -/
theorem lipschitzBound (V V' : BinarySpace E) :
    |(layers V : ℤ) - layers V'| ≤ dsym V V' ∧ dsym V V' ≤ 2 * dist V V' ∧
    layers V ≤ 2 * dreg V ∧
    ∀ {X : Type} [Fintype X] (W : BinarySpace X) (m : ℕ),
      FanoSum (· = fano) W m → (m + 1) / 2 ≤ dreg W := by
  sorry

/-- Theorem 5.6 (Sharp layer bound). Twice the spread bounds the number of nonregular
layers and is bounded by twice the binary logarithm of μ rounded down. Equality is
attained for each t on 14t elements, including the empty ground set. -/
theorem sharpLayerBound (L : RationalSpace E) :
    (layers (bin L) ≤ 2 * spread L ∧ 2 * spread L ≤ 2 * Nat.log 2 (μ L)) ∧
    ∀ t : ℕ, ∃ W : RationalSpace (Fin (14 * t)),
      μ W = 2 ^ t ∧ spread W = t ∧ layers (bin W) = 2 * t := by
  sorry

/-- Remark 5.7. Replacing row four leaves 448 nonzero unimodular maximal minors.
Normalization on a unimodular basis gives a TU matrix whose binary row space contains the six
unchanged rows modulo two.
The example attains twice its distance to regularity in layers. -/
theorem sharpDistanceWitness :
    witnessBases.card = 3432 ∧ (∀ J ∈ witnessBases, magnitude replacedMatrix J ≤ 1) ∧
    (witnessBases.filter fun J ↦ magnitude replacedMatrix J ≠ 0).card = 448 ∧
    (∃ (J : Fin 7 → Fin 14) (T : Matrix (Fin 7) (Fin 14) ℤ),
      magnitude replacedMatrix J = 1 ∧ replacedMatrix.submatrix id J * T = replacedMatrix ∧
      TU T ∧ ∀ i : Fin 7, i ≠ 3 →
        (witnessMatrix.map (Int.castRingHom (ZMod 2))).row i ∈ row₂ T ⊓ bin (row witnessMatrix)) ∧
    dreg (bin (row witnessMatrix)) = 1 ∧ layers (bin (row witnessMatrix)) = 2 := by
  sorry

/-- Corollary 5.8 (Lower bound). The logarithmic lower bound is realized under each
positive cap D, and hence applies to every constant in Theorem A. -/
theorem regularDistanceLowerBound (D : ℕ) (hD : 1 ≤ D) :
    (∃ (X : Type) (_ : Fintype X) (L : RationalSpace X),
      μ L ≤ D ∧ Nat.log 2 D ≤ dreg (bin L)) ∧
    ∀ C, RegularBound D C → Nat.log 2 D ≤ C := by
  sorry

/-- Theorem 5.9 (Linking pairing). The largest p-adic valuation of a nonzero maximal minor bounds
triangular list length k. Then pᵏ divides adapted determinants. Every coordinate minor admits a lift
and linear injections of its cycles and cocycles preserving disjointness and pairing values.
Over 𝔽₂, bilinear extension and vanishing of either minor-monotone invariant
detect regularity. `triCross` is additive and `tri ≥ m` for a direct sum of m nonregular spaces. -/
theorem linkingPairing :
    (∀ (p : ℕ) [Fact p.Prime] {n : ℕ} (V : Submodule (ZMod p) (E → ZMod p))
      (A : Matrix E (Fin n) ℤ), Lift p A V →
      (∀ {k : ℕ} (x : Fin k → E → ZMod p) (t : Fin k → Fin n → ZMod p), TriangularList A x t →
        k ≤ maxExponent p A ∧ ∀ J, AdaptedRowBasis A x J → (p : ℤ) ^ k ∣ (A.submatrix J id).det) ∧
      ∀ {X : Type} [Fintype X] (W : Submodule (ZMod p) (X → ZMod p)), CoordinateMinor V W →
        ∃ (r : ℕ) (B : Matrix X (Fin r) ℤ), Lift p B W ∧ RestrictsPairing V A W B) ∧
    (∀ {n : ℕ} (V : BinarySpace E) (A : Matrix E (Fin n) ℤ), Lift 2 A V →
      (Regular V ↔ BilinearOnDisjoint V A)) ∧
    (∀ V : BinarySpace E, triCross V ≤ tri V ∧
      (∀ {X : Type} [Fintype X] (W : BinarySpace X), CoordinateMinor V W →
        triCross W ≤ triCross V ∧ tri W ≤ tri V) ∧
      (triCross V = 0 ↔ Regular V) ∧ (tri V = 0 ↔ Regular V) ∧
      ∀ {X : Type} [Fintype X] (W : BinarySpace X),
        triCross (directSum V W) = triCross V + triCross W) ∧
    (∀ {m : ℕ} {X : Fin m → Type} [∀ i, Fintype (X i)] (V : ∀ i, BinarySpace (X i)),
      (∀ i, ¬ Regular (V i)) → m ≤ tri (familySum V)) := by
  sorry

/-- Corollary 5.10 (Fano exclusion). Fano packing is bounded by the two triangular
invariants. For a reduction of cap D the larger invariant is at most ⌊log₂ D⌋. -/
theorem fanoExclusion (V : BinarySpace E) :
    (pack V ≤ triCross V ∧ triCross V ≤ tri V) ∧
    ∀ {X : Type} [Fintype X] (L : RationalSpace X) (D : ℕ), μ L ≤ D →
      pack (bin L) ≤ tri (bin L) ∧ tri (bin L) ≤ Nat.log 2 D := by
  sorry

/-- Theorem 5.11 (Layers and packing). Packing is at most the layer number.
At or above the given threshold, one can require t identical Fano or dual Fano blocks. -/
theorem layersAndPacking (V : BinarySpace E) :
    pack V ≤ layers V ∧ ∀ t : ℕ, 1 ≤ t →
      2 * (2 ^ 12 + 1) ^ (2 ^ 12 * (3 * t - 3) + 1) ≤ layers V →
        t ≤ pack V ∧ ∃ U, (U = fano ∨ U = dual fano) ∧ HasFanoPacking V t (· = U) := by
  sorry

/-- Proposition 6.1 (Sums). Direct sum, parallel extension, 2-gluing at non-loops
and triangle gluing preserve regularity. The disjoint union tags the two ground sets. -/
theorem regularSums {X : Type} [Fintype X] (V₁ : BinarySpace E) (V₂ : BinarySpace X)
    (h₁ : Regular V₁) (h₂ : Regular V₂) :
    Regular (directSum V₁ V₂) ∧ (∀ f, Regular (parallelExtension V₁ f)) ∧
    (∀ s s', Nonloop V₁ s → Nonloop V₂ s' →
      Regular (glue V₁ V₂ (fun _ : Unit ↦ s) (fun _ ↦ s'))) ∧
    (∀ S S', Triangle V₁ S → Triangle V₂ S' → Regular (glue V₁ V₂ S S')) := by
  sorry

/-- Lemma 6.2 (Attaching regular pieces). Along possibly overlapping interfaces of
size at most three the center has even traces and each regular piece has every even
trace. The attachment has distance between the original distance and three times it. -/
theorem attachingRegularPieces {I : Type} [Fintype I] (V : BinarySpace E)
    (S : I → Set E) (B : I → Type) [∀ i, Fintype (B i)]
    (V' : ∀ i, BinarySpace (↥(S i) ⊕ B i)) (size : ∀ i, (S i).ncard ≤ 3)
    (even : ∀ i, proj V (S i) ≤ evenSpace (S i)) (regular : ∀ i, Regular (V' i))
    (full : ∀ i, (V' i).map (read (ZMod 2) Sum.inl) = evenSpace (S i)) :
    dreg V ≤ dreg (attached V S B V') ∧ dreg (attached V S B V') ≤ 3 * dreg V := by
  sorry

/-- Theorem 6.3 (Bounded branch-width). Twice the product of layer number and
branch-width bounds the distance to regularity. -/
theorem boundedBranchWidth (V : BinarySpace E) :
    dreg V ≤ 2 * layers V * branchWidth V := by
  sorry

/-- Theorem 6.4 (Signed sum trees). The index `.idx n` gives the column count even when the TU
matrix has no rows. For n ≥ 1 construct a proper tree with at most 10n bags and 61n occurrences.
Bags are directed graphic, directed cographic or explicit parallel extensions of R₁₀. Signs agree
on each triangle separator. Matching recovers the binary cycles and integer kernel. Time (exponent
`d`) covers writing compact vertex counts and endpoint indices. Register width has exponent `e`. -/
theorem signedSumTrees :
    ∃ (q : Program) (d e : ℕ), ∀ {k n : ℕ} (T : Matrix (Fin k) (Fin n) ℤ),
      1 ≤ n → TU T → StrongRun q d e (n + k) (.pair (.idx n) (.integerMatrix T))
        (fun out ↦ ∃ (b l : ℕ) (S : SignedSumTree n b l), S.Valid T ∧ out = S.indexedEncode) := by
  sorry

/-- Corollary 6.5 (Sides of a sum tree). `M` is the cycle space and `dual M` is the row space.
Cycles glue across `j` along equal traces. Each side realizes every trace. For cycles supported
on the separator the trace space is zero for sizes 0 and 1 and the span of `(1,1,1)` for size 3.
Matroid connectivity `conn (dual M)` is the separator size minus this space's dimension. -/
theorem sidesOfSumTree {b l : ℕ} (T : SumTree E b l) (M : BinarySpace E)
    (represents : T.Represents M) (copies : T.ValidCopies) (j : Fin l) :
    (∀ x, x ∈ M ↔ ∃ d, T.SideCycle j false x d ∧ T.SideCycle j true x d) ∧
    (∀ s, (∀ d, ∃ x, T.SideCycle j s x d) ∧
      (∀ d, T.SideCycle j s 0 d ↔ d ∈ T.separatorLine j)) ∧
    (let c := conn (dual M) (T.shore j true)
     c = T.size j - finrank (ZMod 2) (T.separatorLine j) ∧
       (T.size j = 0 → c = 0) ∧ (T.size j = 1 → c = 1) ∧ (T.size j = 3 → c = 2)) := by
  sorry

/-- Theorem 6.6 (Graphic structure under a small-side designation). In one polarity
of the nearby regular space, take disjoint small sets of the indicated orders.
The elementary tests orthogonal to their sections read exactly a graph cut space.
The indexing type may be empty. -/
theorem graphicStructure [Nonempty E] (V V' : BinarySpace E) (t w : ℕ)
    (regular : Regular V') (close : dist V V' ≤ t) (hw : 2 * t + 10 < w)
    (small : Set E → Prop) (designation : SmallSideDesignation V w small) :
    ∃ (V'' : BinarySpace E) (I : Type) (_ : Fintype I) (S : I → Set E) (A : BinarySpace E),
      (V'' = V' ∨ V'' = dual V') ∧ Pairwise (Disjoint on S) ∧
      (∀ i, small (S i) ∧ conn V' (S i) ≤ 2 ∧ conn V (S i) ≤ 2 * t + 2) ∧
      SectionSum V'' S A ∧ GraphicReadings V'' A := by
  sorry

open GraphicReadouts (PairGenerating) in
/-- Lemma 6.7 (Readout calculus). The pair bound characterizes pair generation of a
readout. Products, pins, summing outputs and equating and dropping them preserve pair
generation. If a pair-generating relation lies within distance b of the readout, there is
a repaired display satisfying the pair bound. The physical spaces and their respective kernels
are each at distance at most b. -/
theorem readoutCalculus {O : Type} [Fintype O] :
    (∀ D : Display E O, D.PairBound ↔ PairGenerating D.readout) ∧
    (∀ {X O' : Type} [Fintype X] [Fintype O'] (S : ReadoutRelation E O)
      (S' : ReadoutRelation X O'), PairGenerating S → PairGenerating S' →
        PairGenerating (relationProduct S S')) ∧
    (∀ S : ReadoutRelation E O, PairGenerating S → ∀ o : O, PairGenerating (pinned S {.inr o})) ∧
    (∀ S : ReadoutRelation E (O ⊕ Fin 2), PairGenerating S →
      PairGenerating (sumOutputs S) ∧ PairGenerating (equateAndDrop S)) ∧
    (∀ (D : Display E O) (S : ReadoutRelation E O) (b : ℕ),
      PairGenerating S → dist D.readout S ≤ b → ∃ D' : Display E O, D'.PairBound ∧
        dist D.T D'.T ≤ b ∧ dist D.physicalKernel D'.physicalKernel ≤ b) := by
  sorry

open GraphicReadouts (h₀ h₁ t EvenRelation PairGenerating PinnedDistances) in
/-- Theorem 6.8 (Graphic readout). The witness dimension t is at most 3k(T,P), where k(T,P)
is the minimum rank of a correction to rows of weight at most two, maximized over coordinate bases.
Every even relation has an even pair-generating repair within `h₀ t`. If each physical pinning gives
outputs within k of a space spanned in weight ≤ 2, a pair-generating repair costs ≤ `h₀ (3 * k)`.
One display repair within `h₁ k` works for all linear extensions and preserves evenness. -/
theorem graphicReadout :
    ∀ {E O : Type} [Fintype E] [Fintype O],
      (∀ D : Display E O, t D.readout ≤ 3 * arrayRank D) ∧
      (∀ S : ReadoutRelation E O, EvenRelation S →
        ∃ S' : ReadoutRelation E O, EvenRelation S' ∧ PairGenerating S' ∧
          dist S S' ≤ h₀ (t S)) ∧
      (∀ (S : ReadoutRelation E O) (k : ℕ),
        PinnedDistances S k →
        ∃ S' : ReadoutRelation E O, PairGenerating S' ∧ dist S S' ≤ h₀ (3 * k)) ∧
      (∀ (D : Display E O) (k : ℕ), arrayRank D ≤ k →
        ∃ D' : Display E O, D'.PairBound ∧ dist D.readout D'.readout ≤ h₁ k ∧
          dist D.T D'.T ≤ h₁ k ∧ dist D.physicalKernel D'.physicalKernel ≤ h₁ k ∧
          (∀ P, ExtendsDisplay D P → ∃ P', ExtendsDisplay D' P' ∧
            finrank (ZMod 2) (LinearMap.range (P - P')) ≤ h₁ k) ∧
          (EvenRelation D.readout → EvenRelation D'.readout)) := by
  sorry

/-- Theorem 6.10 (Reduction theorem). For at most k layers, `dreg` is bounded given `dreg ≤ a`
on all internally four-connected minors, branch-width ≤ a (giving 2ka), a nearby frame with small
cells of bounded width or `dreg`, or adding rows with the pair bound to a space of `dreg ≤ a`. -/
theorem reductionTheorem (k a : ℕ) :
    ∃ B : ℕ, ∀ {E : Type} [Fintype E] (V : BinarySpace E), layers V ≤ k →
      (((∀ {X : Type} [Fintype X] (W : BinarySpace X), CoordinateMinor V W →
          InternallyFourConnected W → dreg W ≤ a) ∨
        branchWidth V ≤ a ∨ NearFrame V a ∨ AddedRows V a) → dreg V ≤ B) ∧
      (branchWidth V ≤ a → dreg V ≤ 2 * k * a) := by
  sorry

/-- Theorem 6.11 (Compression stability). Compression cannot increase the layer number.
The original layer number and the distances to regularity of the compressed space and the
device projections bound the original distance to regularity.

In (2), `W₁` and `W₂` denote the compressed spaces `V̄₁` and `V̄₂`. Start with bounded layers,
`dreg → ∞` and smaller shore size bounded by a fixed nondecreasing function of cut order.
Each round makes a bounded edit, then compresses. The branch-widths of the edited space projected
onto device complements must tend to infinity uniformly over devices. Round two starts from `W₁`
or its dual. Both rounds preserve bounded layers and `dreg → ∞`. In either polarity, a fixed
distance bound to graphic amalgams bounds the smaller shore width. At bounded cut order, one
shore has bounded projection rank in `W₁` and one has bounded projection width in `W₂`.

Large clique minors transfer across bounded edits and back through compression. -/
theorem compressionStability :
    (∃ B : ℕ → ℕ → ℕ → ℕ, ∀ {E X : Type} [Fintype E] [Fintype X]
      (V : BinarySpace E) (W : BinarySpace X) (D : Compression E X), D.Realizes V W →
      layers W ≤ layers V ∧ dreg V ≤ B (layers V) (dreg W) (deviceDistance D V)) ∧
    (∀ {E X Y : ℕ → Type} [∀ i, Fintype (E i)] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
      (V : ∀ i, BinarySpace (E i)) (W₁ Y₁ : ∀ i, BinarySpace (X i)) (W₂ : ∀ i, BinarySpace (Y i))
      (k : ℕ) (s : ℕ → ℕ), Monotone s → (∀ i, layers (V i) ≤ k) →
      Filter.Tendsto (fun i ↦ dreg (V i)) Filter.atTop Filter.atTop →
      (∀ i (S : Set (E i)), min S.ncard Sᶜ.ncard ≤ s (conn (V i) S)) →
      CompressionRound V W₁ → (∀ i, Y₁ i = W₁ i ∨ Y₁ i = dual (W₁ i)) →
      CompressionRound Y₁ W₂ →
        StableSequence W₁ ∧ StableSequence W₂ ∧
        (∀ c : ℕ, ∃ r : ℕ, ∀ i (S : Set (X i)), conn (W₁ i) S ≤ c →
          min (finrank (ZMod 2) (proj (W₁ i) S)) (finrank (ZMod 2) (proj (W₁ i) Sᶜ)) ≤ r) ∧
        (∀ c : ℕ, ∃ w : ℕ, ∀ i (S : Set (Y i)), conn (W₂ i) S ≤ c →
          min (branchWidth (proj (W₂ i) S)) (branchWidth (proj (W₂ i) Sᶜ)) ≤ w)) ∧
    (∀ b n : ℕ, 3 ≤ n → ∃ m : ℕ,
      (∀ {E : Type} [Fintype E] (V V' : BinarySpace E), dist V V' ≤ b →
        (CoordinateMinor V (cliqueCut m) → CoordinateMinor V' (cliqueCut n)) ∧
        (ExcludesClique V n → ExcludesClique V' m)) ∧
      (∀ {E X : Type} [Fintype E] [Fintype X] (V : BinarySpace E) (W : BinarySpace X)
        (D : Compression E X), D.Realizes V W →
        (CoordinateMinor W (cliqueCut m) → CoordinateMinor V (cliqueCut n)) ∧
        (CoordinateMinor (dual W) (cliqueCut m) → CoordinateMinor (dual V) (cliqueCut n)) ∧
        (ExcludesClique V n → ExcludesClique W m))) := by
  sorry

/-- Theorem 6.12 (Regular recovery). For fixed `a`, the only input is a binary basis of a space
promised to have `dreg ≤ a`. The output is a full-row-rank TU matrix whose binary row space lies
within `K₁` of that space. `d` is the time exponent and `e` the register-width exponent. Both bounds
are polynomial in `n + 1` since the basis has at most `n` rows of constant-width entries. -/
theorem regularRecovery (a : ℕ) :
    ∃ (K₁ : ℕ) (q : Program) (d e : ℕ), ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      LinearIndependent (ZMod 2) A.row →
      (∃ V', Regular V' ∧ dist (binarySpan A) V' ≤ a) →
      StrongRun q d e (r + n) (binaryInput A) (RegularOutput (binarySpan A) K₁) := by
  sorry

end GroupOptimization.DeltaModularIP
