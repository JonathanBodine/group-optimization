module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Regularity

/-!
# Binary relations, displays, witnesses and compression
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.GraphicReadouts

open Function Module
open scoped Classical

variable {I E O R D : Type}

/-- Appendix B.4. A section is obtained by pinning any set of positions. -/
def IsSection (S X : BinarySpace I) : Prop := ∃ Y, X = pin S Y

/-- Appendix B.4. A relation S on physical positions E and outputs O. -/
abbrev Relation (E O : Type) := BinarySpace (E ⊕ O)

/-- Appendix B.4. Read just the outputs of a vector. -/
def outputs (E O : Type) := read (ZMod 2) (Sum.inr : O → E ⊕ O)

/-- Appendix B.4. The attainable outputs A_S(Y) after physical pins Y. -/
def attainable (S : Relation E O) (Y : Set E) : BinarySpace O :=
  (pin S (Sum.inl '' Y)).map (outputs E O)

/-- Appendix B.4. Hamming weight on finite index sets, including restriction outputs. The support
must be finite because ncard assigns zero to an infinite set. -/
def weight (x : I → ZMod 2) := (support x).ncard

/-- Appendix B.4. On a finite ground set, the vectors of weight at most two in A span A. The
weight test requires finite support. -/
def PairSpanned (A : BinarySpace I) : Prop :=
  A ≤ Submodule.span (ZMod 2) {x | x ∈ A ∧ weight x ≤ 2}

/-- Section 6.4. Test the attainable output space for each set of physical pins. -/
def PairGeneratingOn (A : Set E → BinarySpace O) : Prop := ∀ Y, PairSpanned (A Y)

/-- Section 6.4 and Appendix B.4. Pair generation holds after every physical pinning. -/
def PairGenerating (S : Relation E O) : Prop := PairGeneratingOn (attainable S)

/-- Section 6.4. Every vector of an even relation has even output weight. -/
def EvenRelation [Fintype O] (S : Relation E O) : Prop :=
  ∀ w ∈ S, ∑ o, w (.inr o) = 0

/-- Appendix B.4. Restriction to B bijects X with all binary assignments on B. -/
abbrev CoordinateBasis (X : BinarySpace I) (B : Set I) : Prop :=
  IsCoordinateBasis X B

/-- Appendix B.4. The vector x reads the unit at b on B. For a coordinate basis it is the unique
unit preimage. Lemma B.7 also uses unit readings on free pins. -/
def UnitPreimage (X : BinarySpace I) (B : Set I) (b : I) (x : I → ZMod 2) : Prop :=
  x ∈ X ∧ ∀ i ∈ B, x i = if i = b then 1 else 0

/-- Appendix B.4. The three pairwise disjoint coordinate bases of a witness. Indices 0, 1, 2 stand
for the paper's lists 1, 2, 3. -/
def OutputBases (X : Relation E O) (B : Fin 3 → Set (E ⊕ O)) : Prop :=
  Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
  ∀ i, B i ⊆ Set.range Sum.inr ∧ CoordinateBasis X (B i)

/-- Appendix B.4. A witness is a section with three disjoint output bases. -/
def Witness (S X : Relation E O) : Prop := IsSection S X ∧ ∃ B, OutputBases X B

/-- Section 6.4 and Appendix B.4. The largest dimension t(S) of a witness. -/
def t (S : Relation E O) : ℕ :=
  sSup {n | ∃ X, Witness S X ∧ finrank (ZMod 2) X = n}

/-- Lemma B.5 (Witness bound). After every physical pinning, the attainable space is within k of a
space generated in weight at most two. -/
def PinnedDistances (S : Relation E O) (k : ℕ) : Prop :=
  ∀ Y, ∃ V, PairSpanned V ∧ dist (attainable S Y) V ≤ k

/-- Section 6.4 and Lemma B.6 (Arrays give pinned distances). The readout is the
graph of P on T. -/
def readout (T : BinarySpace E) (P : T →ₗ[ZMod 2] (O → ZMod 2)) : Relation E O :=
  LinearMap.range (LinearMap.pi (Sum.elim
    (fun e ↦ (LinearMap.proj e).comp T.subtype) (fun o ↦ (LinearMap.proj o).comp P)))

/-- Section 6.4, Lemma B.6 and Theorem 9.7(1). On finite physical and output sets, each
physical coordinate basis of S admits one correction space of dimension at most k. Subtracting
a suitable vector of this space from each unit readout leaves at most two nonzero outputs. -/
def CorrectionBound (S : Relation E O) (k : ℕ) : Prop :=
  ∀ B ⊆ Set.range (Sum.inl : E → E ⊕ O), CoordinateBasis S B →
    ∃ R : BinarySpace O, finrank (ZMod 2) R ≤ k ∧
      ∀ b ∈ B, ∀ w, UnitPreimage S B b w → ∃ e ∈ R, weight (outputs E O w - e) ≤ 2
/-- Section 6.4 and Lemma B.6 (Arrays give pinned distances). The inequality k(T,P) ≤ k. A
coordinate basis of T is read on the physical part of its graph. A change of rank at most k means
all row corrections lie in one space R of dimension at most k for that basis. -/
def ArrayBound (T : BinarySpace E) (P : T →ₗ[ZMod 2] (O → ZMod 2)) (k : ℕ) : Prop :=
  CorrectionBound (readout T P) k

end GroupOptimization.DeltaModularIP.GraphicReadouts

namespace GroupOptimization.DeltaModularIP.BinaryReduction

open Module Matrix Function GroupSFM.Machine
open scoped Classical

open GroupOptimization.DeltaModularIP renaming pin → pinned

variable {E X O I : Type} {p n k : ℕ}

/-- Theorem 6.6 (Graphic structure under a small-side designation). Orient the cuts of order below
w with small singletons and no cover by three small shores. -/
structure SmallSideDesignation (V : BinarySpace E) (w : ℕ) (small : Set E → Prop) : Prop where
  order : ∀ S, small S → conn V S < w
  orient : ∀ S, conn V S < w → (small S ↔ ¬ small Sᶜ)
  single : ∀ e, conn V {e} < w → small {e}
  avoid : ∀ X Y Z, small X → small Y → small Z → X ∪ Y ∪ Z ≠ Set.univ

/-- Theorem 6.6 (Graphic structure under a small-side designation). A is the direct sum of the
sections on pairwise disjoint sets, extended by zero. The indicator of each set selects the
corresponding summand. -/
def SectionSum (W : BinarySpace E) (S : I → Set E) (A : BinarySpace E) : Prop :=
  ∀ x, x ∈ A ↔ support x ⊆ ⋃ i, S i ∧ ∀ i, (S i).indicator x ∈ W

/-- Theorem 6.6 (Graphic structure under a small-side designation). Read W by dot products against
the elementary vectors of the orthogonal complement of A. Over 𝔽₂ edge differences are sums of
endpoint values. The endpoint maps allow both loops and parallel edges. -/
def GraphicReadings [Fintype E] (W A : BinarySpace E) : Prop :=
  let Z := {z : E → ZMod 2 // Elementary (dual A) z}
  let tests := LinearMap.pi (fun z : Z ↦ dotProductBilin (ZMod 2) (ZMod 2) z.val)
  ∃ (Θ : Type) (_ : Fintype Θ) (a b : Z → Θ),
    W.map tests = LinearMap.range (LinearMap.pi fun z : Z ↦
      (LinearMap.proj (a z) : (Θ → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (b z))

/-- Section 6.4 and Appendix B.4. A relation is any binary subspace on the disjoint union of
physical coordinates E and output coordinates O. A display gives the special case of a graph. -/
abbrev ReadoutRelation := GraphicReadouts.Relation

/-- Lemma 6.7 (Readout calculus). A display consists of a physical subspace T and a
linear map on T. -/
structure Display (E O : Type) where
  T : BinarySpace E
  P : T →ₗ[ZMod 2] (O → ZMod 2)

namespace Display

variable (D : Display E O)

/-- Lemma 6.7 (Readout calculus). The readout is the graph of the display map. -/
abbrev readout : ReadoutRelation E O := GraphicReadouts.readout D.T D.P

/-- Lemma 6.7 (Readout calculus). Each elementary physical word gives at most two
nonzero outputs. -/
def PairBound : Prop := ∀ x : D.T, Elementary D.T x.val → (support (D.P x)).ncard ≤ 2

/-- Lemma 6.7 (Readout calculus). Keep the kernel in the common physical coordinate space. -/
def physicalKernel : BinarySpace E := (LinearMap.ker D.P).map D.T.subtype

end Display

export GraphicReadouts (attainable)

/-- Lemma 6.7(2) (Readout calculus). The two factors have independent physical
and output labels. -/
def relationProduct {O' : Type} (S : ReadoutRelation E O) (S' : ReadoutRelation X O') :
    ReadoutRelation (E ⊕ X) (O ⊕ O') :=
  S.comap (read (ZMod 2) (Sum.map Sum.inl Sum.inl)) ⊓
    S'.comap (read (ZMod 2) (Sum.map Sum.inr Sum.inr))

/-- Lemma 6.7(2) (Readout calculus). Mark two distinct outputs as the last two positions and
replace them by a single output equal to their sum. -/
def sumOutputs (S : ReadoutRelation E (O ⊕ Fin 2)) : ReadoutRelation E (O ⊕ Unit) :=
  S.map (LinearMap.pi (Sum.elim (fun e ↦ LinearMap.proj (.inl e))
    (Sum.elim (fun o ↦ LinearMap.proj (.inr (.inl o))) (fun _ ↦
      LinearMap.proj (.inr (.inr 0)) + LinearMap.proj (.inr (.inr 1))))))

/-- Lemma 6.7(2) (Readout calculus). Pin the sum of the two outputs to zero and drop it. -/
def equateAndDrop (S : ReadoutRelation E (O ⊕ Fin 2)) : ReadoutRelation E O :=
  (pinned (sumOutputs S) {.inr (.inr ())}).map (read (ZMod 2) (Sum.map id Sum.inl))

/-- Theorem 6.8 (Graphic readout). The rows of the array are the outputs at the unique preimages
of the basis unit vectors. Q is the corrected array. The cost is the rank of the change. -/
def arrayCost (D : Display E O) (B : Set E) : ℕ :=
  sInf {r | ∃ (x : B → D.T) (Q : B → O → ZMod 2),
    (∀ b c : B, (x b).val c.val = if c = b then 1 else 0) ∧
    (∀ b, (support (Q b)).ncard ≤ 2) ∧
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun b ↦ D.P (x b) - Q b)) = r}

/-- Theorem 6.8 (Graphic readout). k(T,P) takes the worst array cost over coordinate bases. -/
def arrayRank (D : Display E O) : ℕ :=
  sSup {r | ∃ B : Set E, IsCoordinateBasis D.T B ∧ arrayCost D B = r}

/-- Theorem 6.8(3) (Graphic readout). A linear map on all physical words extends
the display map. -/
def ExtendsDisplay (D : Display E O) (P : (E → ZMod 2) →ₗ[ZMod 2] (O → ZMod 2)) : Prop :=
  ∀ x : D.T, P x.val = D.P x

/-- Theorem 6.10(3) (Reduction theorem). Every cell satisfies one of the two local bounds,
measured on the projection of the frame itself. -/
def NearFrame [Finite E] (V : BinarySpace E) (a : ℕ) : Prop :=
  ∃ (V' : BinarySpace E) (Θ C : Type) (_ : Fintype Θ) (_ : Fintype C)
    (F : GraphicFrame E Θ C), F.Represents V' ∧ F.SmallCells ∧ dist V V' ≤ a ∧
    ∀ c, let W := proj V' (F.cell ⁻¹' {c})
         dreg W ≤ a ∨ branchWidth W ≤ a

/-- Theorem 6.10(4) (Reduction theorem). The extra rows P send each elementary vector of the
binary kernel of M to a word of weight at most two. -/
def AddedRows [Fintype E] (V : BinarySpace E) (a : ℕ) : Prop :=
  ∃ (r s : ℕ) (M : Matrix (Fin r) E (ZMod 2)) (P : Matrix (Fin s) E (ZMod 2)),
    V = Submodule.span (ZMod 2) (Set.range (Matrix.fromRows M P).row) ∧
    dreg (Submodule.span (ZMod 2) (Set.range M.row)) ≤ a ∧
    ∀ z, Elementary (LinearMap.ker M.mulVecLin) z → (support (P *ᵥ z)).ncard ≤ 2

/-- Theorem 6.11(1) (Compression stability). Maximum distance of a device projection, with the
empty supremum in ℕ equal to zero. -/
def deviceDistance (D : Compression E X) (V : BinarySpace E) : ℕ :=
  Finset.univ.sup fun i ↦ dreg (proj V {e | D.tag e = some i})

/-- Theorem 6.11(2) (Compression stability). One round is a uniformly bounded edit followed by
compression. For each width threshold the same starting index works for every device. The
condition is vacuous at indices without devices. -/
def CompressionRound {E X : ℕ → Type} [∀ i, Finite (E i)]
    (V : ∀ i, BinarySpace (E i)) (W : ∀ i, BinarySpace (X i)) : Prop :=
  ∃ (b : ℕ) (U : ∀ i, BinarySpace (E i)) (D : ∀ i, Compression (E i) (X i)),
    (∀ i, dist (V i) (U i) ≤ b ∧ (D i).Realizes (U i) (W i)) ∧
    ∀ w : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j : Fin (D i).count,
      w ≤ branchWidth (proj (U i) {e | (D i).tag e ≠ some j})

/-- Theorem 6.11(2) (Compression stability). In either polarity, a fixed distance bound to an
amalgam forces a uniform width bound on one shore. Both widths use W itself, also when the
distance is measured from its orthogonal complement. -/
def ExcludesAmalgams {X : ℕ → Type} [∀ i, Fintype (X i)]
    (W : ∀ i, BinarySpace (X i)) : Prop :=
  ∀ a : ℕ, ∃ w : ℕ, ∀ i (S : Set (X i)) (A : BinarySpace (X i)), GraphicAmalgam A S →
    dist (W i) A ≤ a ∨ dist (dual (W i)) A ≤ a →
    min (branchWidth (proj (W i) S)) (branchWidth (proj (W i) Sᶜ)) ≤ w

/-- Theorem 6.11(2) (Compression stability). After each round the layer counts are uniformly
bounded and the distances to regularity tend to infinity. For each fixed distance bound to a
graphic amalgam, in either polarity, at least one shore has uniformly bounded projection width.
Both shore projections are taken in W, even for a bound on the dual. -/
def StableSequence {X : ℕ → Type} [∀ i, Fintype (X i)]
    (W : ∀ i, BinarySpace (X i)) : Prop :=
  (∃ k, ∀ i, layers (W i) ≤ k) ∧
    Filter.Tendsto (fun i ↦ dreg (W i)) Filter.atTop Filter.atTop ∧ ExcludesAmalgams W

/-- Theorem 6.11(3) (Compression stability). Edges of Kₙ are indexed once, from the smaller to the
larger endpoint. Its cut space consists of all vertex-potential differences. -/
def cliqueCut (n : ℕ) : BinarySpace {ij : Fin n × Fin n // ij.1 < ij.2} :=
  LinearMap.range (LinearMap.pi fun ij ↦
    (LinearMap.proj ij.val.1 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj ij.val.2)

/-- Theorem 6.11(3) (Compression stability). Neither polarity has a minor equal to the
cut space of Kₙ. -/
def ExcludesClique [Fintype E] (V : BinarySpace E) (n : ℕ) : Prop :=
  ¬ CoordinateMinor V (cliqueCut n) ∧ ¬ CoordinateMinor (dual V) (cliqueCut n)

end GroupOptimization.DeltaModularIP.BinaryReduction
