module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Shared.Walls
public import Challenges.DeltaModularIP.Shared.Readouts

/-!
# Binary charts, sparse and laminar rows, path-width and cyclic gaps
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.UniqueMinor

open Function Matrix Module
open scoped Classical

variable {E R C S T I J K : Type} {n m d p q t N : ℕ}

/-- Definition D.26 (Bordered charts). The three matrices before imposing the response condition.
-/
structure ChartData (R C S T : Type) where
  A : Matrix R C (ZMod 2)
  YIn : Matrix R S (ZMod 2)
  YOut : Matrix T C (ZMod 2)

/-- Definition D.26 (Bordered charts). No nonempty nonsingular square submatrix has zero response.
For differently labelled row and column sets we use row equations. Nonsingularity says that the
left kernel is zero. For output index t the unique solution of x A[I,J] = YOut[t,J] is YOut[t,J]
A[I,J]⁻¹, so x YIn[I,·] is row t of the response. -/
def NonzeroResponses (B : ChartData R C S T) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (i : I → R) (j : J → C),
    Injective i → Injective j →
    ¬ (Nonempty I ∧ Fintype.card I = Fintype.card J ∧
      (∀ x, x ᵥ* B.A.submatrix i j = 0 → x = 0) ∧
      ∀ t, ∃ x, x ᵥ* B.A.submatrix i j = (fun c ↦ B.YOut t (j c)) ∧
        x ᵥ* B.YIn.submatrix i id = 0)

/-- Definition D.26 (Bordered charts). The border bound applies separately to s and r. -/
def BorderedChart [Fintype S] [Fintype T] (h : ℕ) (B : ChartData R C S T) : Prop :=
  Fintype.card S ≤ h ∧ Fintype.card T ≤ h ∧ NonzeroResponses B

/-- Section D.9 (Unique minor partitions). The diagonal, upper and lower blocks of a homogeneous
family, with the common borders on the row and column roles. -/
structure Blocks (p q : ℕ) (S T : Type) where
  B₀ : Matrix (Fin p) (Fin q) (ZMod 2)
  Bplus : Matrix (Fin p) (Fin q) (ZMod 2)
  Bminus : Matrix (Fin p) (Fin q) (ZMod 2)
  YIn : Matrix (Fin p) S (ZMod 2)
  YOut : Matrix T (Fin q) (ZMod 2)

/-- Lemma D.27 (Responses of blocks). The block-Toeplitz matrix with t block rows and columns. -/
def blockMatrix (t : ℕ) (B₀ Bplus Bminus : Matrix I J (ZMod 2)) :
    Matrix (Fin t × I) (Fin t × J) (ZMod 2) :=
  Matrix.of fun a b ↦ if a.1 < b.1 then Bplus a.2 b.2
    else if b.1 < a.1 then Bminus a.2 b.2 else B₀ a.2 b.2

/-- Section D.9 (Unique minor partitions). The lists are disjoint with no repeated row or column,
and every submatrix and both borders have the prescribed values. -/
def Homogeneous (B : ChartData R C S T) (L : Blocks p q S T)
    (rows : Fin t → Fin p → R) (cols : Fin t → Fin q → C) : Prop :=
  Injective (uncurry rows) ∧ Injective (uncurry cols) ∧
  B.A.submatrix (uncurry rows) (uncurry cols) = blockMatrix t L.B₀ L.Bplus L.Bminus ∧
  B.YIn.submatrix (uncurry rows) id = L.YIn.submatrix (Prod.snd : Fin t × Fin p → _) id ∧
  B.YOut.submatrix id (uncurry cols) = L.YOut.submatrix id (Prod.snd : Fin t × Fin q → _)

/-- Lemma D.27(1) (Responses of blocks). For a vanishing sum of powers of Q, the square
block-Toeplitz matrix is invertible and has zero response for every choice of repeated borders.
Twice the order of Q is one such length. -/
def BlockToeplitzZero (S T : Type) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ B₀ Bplus Bminus : Matrix (Fin d) (Fin d) (ZMod 2),
    (B₀ + Bplus).det ≠ 0 → (B₀ + Bminus).det ≠ 0 →
    let Q := (B₀ + Bplus)⁻¹ * (B₀ + Bminus)
    let twice := 2 * orderOf Q
    (1 ≤ twice ∧ ∑ j ∈ Finset.range twice, Q ^ j = 0) ∧
    ∀ t : ℕ, 1 ≤ t → ∑ j ∈ Finset.range t, Q ^ j = 0 →
      let 𝒯 := blockMatrix t B₀ Bplus Bminus
      𝒯.det ≠ 0 ∧ ∀ (YOut : Matrix T (Fin d) (ZMod 2)) (YIn : Matrix (Fin d) S (ZMod 2)),
        YOut.submatrix id (Prod.snd : Fin t × Fin d → Fin d) * 𝒯⁻¹ *
          YIn.submatrix (Prod.snd : Fin t × Fin d → Fin d) id = 0

/-- Lemma D.27(1) (Responses of blocks). The two directions of a possible arc between row i and
column j. -/
def Blocks.arc (L : Blocks p q S T) : Fin p ⊕ Fin q → Fin p ⊕ Fin q → Prop
  | .inl i, .inr j => (L.B₀ + L.Bplus) i j = 1
  | .inr j, .inl i => (L.B₀ + L.Bminus) i j = 1
  | _, _ => False

/-- Lemma D.27(2) (Responses of blocks). In each pair of border classes the two permutation
patterns are excluded, and the row supports are nested. Swapping the two columns covers both
patterns. -/
def MonochromaticFerrers (B : ChartData R C S T) : Prop :=
  ∀ (η : S → ZMod 2) (θ : T → ZMod 2) (i i' : R),
    B.YIn.row i = η → B.YIn.row i' = η →
    let support := fun r : R ↦ {c | B.YOut.col c = θ ∧ B.A r c = 1}
    (∀ c c', B.YOut.col c = θ → B.YOut.col c' = θ →
      ¬ (B.A i c = 1 ∧ B.A i c' = 0 ∧ B.A i' c = 0 ∧ B.A i' c' = 1)) ∧
    (support i ⊆ support i' ∨ support i' ⊆ support i)

/-- Section 9.1. The row space of [Id | A] consists of the vectors (x, x A). -/
def identityRowSpace [Fintype R] (A : Matrix R C (ZMod 2)) : BinarySpace (R ⊕ C) :=
  let left := read (ZMod 2) (Sum.inl : R → R ⊕ C)
  let right := read (ZMod 2) (Sum.inr : C → R ⊕ C)
  LinearMap.ker (right - A.vecMulLinear.comp left)

/-- Introduction to Section 9 (Path-width). Minimize the maximum
prefix connectivity over linear orders, with connectivity as in Section 2.1. -/
def pathWidth [Fintype E] (V : BinarySpace E) : ℕ :=
  sInf {w | ∃ e : E ≃ Fin (Fintype.card E), ∀ k : ℕ, conn V {i | (e i).val < k} ≤ w}

/-- Lemma D.28 (Charts of unique partitions). Binary representation by the column ranks on all
subsets of the ground set. -/
def Represents (M : Matroid E) (A : Matrix I E (ZMod 2)) : Prop :=
  ∀ X : Set E, (M.eRk X).toNat = finrank (ZMod 2) (proj (Submodule.span _ (Set.range A.row)) X)

/-- Corollary 9.2 (Unique minor partitions). The only ordered partition of the complement of S
giving M' by contraction and deletion is (C,D). -/
def UniquePartition (M M' : Matroid E) (S C D : Set E) : Prop :=
  ∀ C' D' : Set E, (Disjoint C' D' ∧ C' ∪ D' = Sᶜ ∧ (M.contract C').delete D' = M') ↔
    C' = C ∧ D' = D

/-- Lemma D.28 (Charts of unique partitions). The columns on C and S₀ form the identity in this
order. -/
def BasisChart (M : Matroid E) (C S₀ : Set E) (A : Matrix (↥C ⊕ ↥S₀) E (ZMod 2)) : Prop :=
  Represents M A ∧
    A.submatrix id (Sum.elim (Subtype.val : C → E) (Subtype.val : S₀ → E)) = 1

/-- Lemma D.28 (Charts of unique partitions). Read the three blocks from the representation on the
basis C ∪ S₀. -/
def chartBlocks (C D S S₀ : Set E) (A : Matrix (↥C ⊕ ↥S₀) E (ZMod 2)) :
    ChartData C D ↥(S \ S₀) S₀ :=
  ⟨A.submatrix Sum.inl (Subtype.val : D → E),
    A.submatrix Sum.inl (Subtype.val : ↥(S \ S₀) → E),
    A.submatrix Sum.inr Subtype.val⟩

/-- Lemma D.28 (Charts of unique partitions). The connectivity of a prefix is the sum of the ranks
of its two shores minus the full rank. Here the finite ground set of M is E. -/
def PrefixOrder [Fintype E] (M : Matroid E) (w : ℕ) : Prop :=
  ∃ e : E ≃ Fin (Fintype.card E), ∀ k : ℕ,
    let X := {i | (e i).val < k}
    (M.eRk X).toNat + (M.eRk Xᶜ).toNat - M.eRank.toNat ≤ w

end GroupOptimization.DeltaModularIP.UniqueMinor

namespace GroupOptimization.DeltaModularIP.BinaryCharts

open Function Matrix Module
open scoped Classical

variable {R C E V : Type} {n ℓ : ℕ}

/-- Introduction to Section 9 (`disk-amalgam.tex`, lines 620–621) and Appendix D.17.
The sparse distance sp(A) is the least rank of a change leaving at most two nonzero
entries in each row. -/
def spd [Fintype C] (A : Matrix R C (ZMod 2)) : ℕ :=
  sInf {r | ∃ B, (A - B).rank = r ∧ ∀ i, (support (B i)).ncard ≤ 2}

/-- Section 9.2 and Appendix D.17. A forbidden sequence has h copies with disjoint
ordered pairs of rows and disjoint ordered triples of columns. The two embeddings
index a role or slot by its copy first. The difference has all three nonzero columns. -/
def ForbiddenSequence (A : Matrix R C (ZMod 2)) (h : ℕ) : Prop :=
  ∃ (r : Fin h × Fin 2 ↪ R) (c : Fin h × Fin 3 ↪ C)
    (B₀ upper lower : Matrix (Fin 2) (Fin 3) (ZMod 2)),
    (∀ i j, A.submatrix (fun a ↦ r (i, a)) (fun b ↦ c (j, b)) =
      if i = j then B₀ else if i < j then upper else lower) ∧
    Set.range (B₀ - upper).col = {![1, 0], ![0, 1], ![1, 1]}

/-- Introduction to Section 9 (`disk-amalgam.tex`, lines 621–623) and Lemma D.44 (Three copies).
Any two row supports are disjoint or nested. -/
def LaminarRowSupports (A : Matrix R C (ZMod 2)) : Prop :=
  ∀ i j, Disjoint (support (A i)) (support (A j)) ∨
    support (A i) ⊆ support (A j) ∨ support (A j) ⊆ support (A i)

/-- Lemma D.47 (Triangular layers). The space represented by columns x consists of the readings
of all linear forms on the ambient binary vector space. -/
def representedSpace {A : Type} [AddCommGroup A] [Module (ZMod 2) A] (x : E → A) :
    BinarySpace E :=
  LinearMap.range (LinearMap.pi fun e ↦ Module.Dual.eval (ZMod 2) A (x e))

/-- Appendix D.23. On a list of n+1 vertices the gap at j ends at j+1, with the
last gap ending at the first vertex. The two ends coincide for a one-vertex list. -/
def gapDifferences (n : ℕ) :
    (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin (n + 1) → ZMod 2) :=
  LinearMap.pi fun j ↦
    (LinearMap.proj j : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj (Disk.next n j)

/-- Equation (D.4). The gap-vertex incidence matrix sends potentials a to u(a). -/
def gapIncidence (n : ℕ) := LinearMap.toMatrix' (gapDifferences n)

/-- Appendix D.23. The solution space of Rw = Hu(a) on physical elements and
listed vertices. Over the binary field the equation reads Rw + Hu(a) = 0. -/
def solutions [Fintype E] (R : Matrix C E (ZMod 2)) (H : Matrix C (Fin (n + 1)) (ZMod 2)) :
    BinarySpace (E ⊕ Fin (n + 1)) :=
  LinearMap.ker (fromCols R (H * gapIncidence n)).mulVecLin

/-- Appendix D.23. The gap relation replaces the potentials of each solution
by their consecutive differences. The vertex relation is the orthogonal complement of S. -/
def gapRelation (S : BinarySpace (E ⊕ Fin (n + 1))) : Set (E ⊕ Fin (n + 1) → ZMod 2) :=
  {z | ∃ a, Sum.elim (z ∘ Sum.inl) a ∈ S ∧ gapDifferences n a = z ∘ Sum.inr}

/-- Lemma D.49 (Three bases near pairs). Projection to a coordinate basis is bijective. -/
abbrev CoordinateBasis (U : BinarySpace E) (I : Set E) : Prop :=
  RegularPatches.CoordinateBasis U I

end GroupOptimization.DeltaModularIP.BinaryCharts

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter GroupSFM.Machine
open scoped Classical

variable {K U E F I J O R C : Type} [Field K] {n r h : ℕ}

/-- Section 9. Pair-generating means that after arbitrary physical pins the
attainable outputs are spanned by attainable vectors of weight at most two. -/
abbrev pairGenerating (S : BinarySpace (E ⊕ O)) := GraphicReadouts.PairGenerating S

/-- Section 9. Every output has even weight. -/
abbrev evenOutputs [Fintype O] (S : BinarySpace (E ⊕ O)) := GraphicReadouts.EvenRelation S

/-- Section 9. Use the pair-generation test for the given physical pin convention.
The comparison relation keeps all physical and output labels. -/
def admitsErrorWith [Fintype O] (pairs : BinarySpace (E ⊕ O) → Prop)
    (S : BinarySpace (E ⊕ O)) (b : ℕ) : Prop :=
  ∃ T, evenOutputs T ∧ pairs T ∧ dist S T ≤ b

/-- Section 9. A relation admits error b on the same labelled elements. -/
def admitsError [Fintype O] (S : BinarySpace (E ⊕ O)) (b : ℕ) :=
  admitsErrorWith pairGenerating S b

/-- Section 9. For a chart with finitely many columns I, the dimension of the span of the
rows indexed by D. On an infinite-dimensional span, `finrank` returns zero. -/
def rowRank (A : J → Bits I) (D : Set J) :=
  finrank (ZMod 2) (Submodule.span (ZMod 2) (A '' D))

/-- Section 9. For finite I, spd(A[D,·]) ≤ k means that each row can be corrected from a
common space of dimension at most k to have at most two nonzero entries. Finiteness matters
both for `finrank` and for `ncard`, which counts an infinite support as zero. -/
def spdLE (A : J → Bits I) (D : Set J) (k : ℕ) :=
  ∃ W : BinarySpace I, finrank (ZMod 2) W ≤ k ∧
    ∀ i ∈ D, ∃ e ∈ W, (support (A i - e)).ncard ≤ 2

/-- Section 9. For finite I, lmd(A[D,·]) ≤ k means that a correction of row rank at most k
makes all pairs of supports nested or disjoint. Finiteness ensures that `rowRank` measures
the dimension of the correction. -/
def lmdLE (A : J → Bits I) (D : Set J) (k : ℕ) :=
  ∃ B : J → Bits I, (∀ i ∈ D, ∀ j ∈ D, support (B i) ⊆ support (B j) ∨
    support (B j) ⊆ support (B i) ∨ Disjoint (support (B i)) (support (B j))) ∧
    rowRank (A-B) D ≤ k

/-- Section 9. The map from vertex potentials to cyclic gap differences. -/
abbrev gaps (n : ℕ) : Bits (Fin (n+1)) →ₗ[ZMod 2] Bits (Fin (n+1)) := BinaryCharts.gapDifferences n

/-- Section 9. On rows the transpose sends gap coefficients to the consecutive
column differences, placing the difference with the preceding gap at each vertex. -/
def cyclicDiff (n : ℕ) := (BinaryCharts.gapIncidence n).vecMulLinear

/-- Introduction to Section 9 and Section 2.1. This is `UniqueMinor.pathWidth`.
For each prefix X, restriction to Xᶜ
has kernel identified with `sect V X`, so dim(sect V X) + dim(proj V Xᶜ) = dim V.
Thus the rank expression below equals dim(proj V X) − dim(sect V X), i.e. `conn V X`. -/
def pathWidth [Fintype E] (V : BinarySpace E) :=
  sInf {w | ∃ e : E ≃ Fin (Fintype.card E), ∀ k : ℕ,
    let X := {i | (e i).val < k}
    finrank (ZMod 2) (proj V X) + finrank (ZMod 2) (proj V Xᶜ) - finrank (ZMod 2) V ≤ w}

/-- Section 9.1. The graph of a linear map restricted to a subspace. -/
def display (V : BinarySpace E) (P : Bits E →ₗ[ZMod 2] Bits O) : BinarySpace (E ⊕ O) :=
  V.comap (read (ZMod 2) Sum.inl) ⊓
    LinearMap.ker (read (ZMod 2) Sum.inr - P.comp (read (ZMod 2) Sum.inl))

/-- Theorem 9.1 (Bordered representations). Write condition (9.1) as row equations.
Expanding `x ᵥ* A.submatrix p q` at j gives ∑ i, x i * A (p i) (q j), and expanding
`x ᵥ* Yin.submatrix p id` at s gives ∑ i, x i * Yin (p i) s. For a nonsingular block,
the unique solution for some output row t must have nonzero product with the input border. -/
def Bordered (A : Matrix R C (ZMod 2)) (Yin : Matrix R I (ZMod 2)) (Yout : Matrix J C (ZMod 2)) :=
  UniqueMinor.NonzeroResponses ⟨A, Yin, Yout⟩

/-- Theorem 9.1 (Bordered representations). For fixed h, the same w bounds the
path-width of the row space of [Id | A] for every finite binary matrix A whose two border
sizes are each at most h and whose borders satisfy (9.1). The display consists of all pairs
(x, xA). The order witnessing the prefix bound may depend on the matrix. -/
def BorderedBound (h w : ℕ) :=
  ∀ {R C I J : Type} [Fintype R] [Fintype C] [Fintype I] [Fintype J]
    (A : Matrix R C (ZMod 2)) (Yin : Matrix R I (ZMod 2)) (Yout : Matrix J C (ZMod 2)),
    Fintype.card I ≤ h → Fintype.card J ≤ h → Bordered A Yin Yout →
    pathWidth (display ⊤ A.vecMulLinear) ≤ w

/-- Corollary 9.2 (Unique minor partitions). Represent the binary matroid by its row space V.
Contract C by zero pins and delete all other elements outside S. Equality to M' on S means
equality of every rank, with the labels fixed. -/
def givesMinor (V : BinarySpace E) (S : Set E) (M' : Matroid S) (C : Set E) :=
  C ⊆ Sᶜ ∧ ∀ X : Set S, (finrank (ZMod 2) (proj (proj (pins V C) S) X) : ℕ∞) = M'.eRk X

/-- Lemma 9.3 (Forbidden sequences and laminar supports). Order the slots so that diagonal
minus upper has columns 10, 01 and 11. Both roles and all three slots are distinct across copies. -/
def forbidden (A : J → Bits I) (h : ℕ) :=
  ∃ (u : Fin h → Bool → J) (v : Fin h → Fin 3 → I) (T B : Bool → Bits (Fin 3)),
    Injective (uncurry u) ∧ Injective (uncurry v) ∧
    (∀ i a b, A (u i a) (v i b) = T a b + (if a then ![0,1,1] else ![1,0,1]) b) ∧
    (∀ i j, i < j → ∀ a b, A (u i a) (v j b) = T a b) ∧
    (∀ i j, i < j → ∀ a b, A (u j a) (v i b) = B a b)

/-- Lemma 9.4 (Uniform alternative over bases). Projection onto a coordinate basis is bijective. -/
abbrev basis (W : BinarySpace J) (D : Set J) :=
  GraphicReadouts.CoordinateBasis W D

/-- Lemma 9.4 (Uniform alternative over bases). A preimage of the unit coordinate at i. -/
abbrev unitAt (W : BinarySpace J) (D : Set J) (i : J) (x : Bits J) :=
  GraphicReadouts.UnitPreimage W D i x

/-- Lemma 9.4 (Uniform alternative over bases). Unit preimages on a basis D, arbitrary off D. -/
def units (W : BinarySpace J) (D : Set J) (v : J → Bits J) :=
  basis W D ∧ ∀ i ∈ D, unitAt W D i (v i)

/-- Lemma 9.4 (Uniform alternative over bases). The sparse row test on supplied unit preimages.
The caller must establish that D is a basis. For a nonbasis, individual unit preimages may
exist, but no family satisfies `units` because it includes `basis W D`. The test is then vacuous. -/
def sparseOnUnits (W : BinarySpace J) (H : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (k : ℕ) :=
  ∀ v, units W D v → spdLE (H ∘ v) D k

/-- Lemma 9.4 (Uniform alternative over bases). The laminar row test on supplied unit preimages.
The caller must establish that D is a basis. For a nonbasis, individual unit preimages may
exist, but no family satisfies `units` because it includes `basis W D`. The test is then vacuous. -/
def laminarOnUnits (W : BinarySpace J) (H : Bits J →ₗ[ZMod 2] Bits I) (D : Set J) (k : ℕ) :=
  ∀ v, units W D v → lmdLE (H ∘ v) D k

/-- Lemma 9.4(1) (Uniform alternative over bases). Rank at a minimal violation and interpolation
from any starting basis. A row correspondence fixes the common rows and pairs all remaining rows. -/
def interpolation (W : BinarySpace J) (H : Bits J →ₗ[ZMod 2] Bits I) (k φ : ℕ) :=
  (∀ D₀ D, basis W D₀ → basis W D → ¬ sparseOnUnits W H D k →
    (∀ B, basis W B → B ≠ D → D ∩ D₀ ⊆ B → B ⊆ D ∪ D₀ → sparseOnUnits W H B k) →
    ∀ v, units W D v → rowRank (H ∘ v) (D \ D₀) ≤ φ) ∧
  ((∃ D, basis W D ∧ ¬ sparseOnUnits W H D k) → ∀ D₀, basis W D₀ →
    ∃ D, basis W D ∧ ¬ sparseOnUnits W H D k ∧
      ∀ v w, units W D v → units W D₀ w → ∀ l : ↥D₀ ≃ ↥D,
        (∀ i : D₀, i.val ∈ D → (l i).val = i.val) →
        (∀ i : D₀, i.val ∉ D → (l i).val ∉ D₀) →
        rowRank (fun i : D₀ ↦ H (w i.val) - H (v (l i).val)) Set.univ ≤ φ)

/-- Lemma 9.4(2) (Uniform alternative over bases). With no columns the difference map is empty. -/
def columnDiff : (n : ℕ) → Bits (Fin n) →ₗ[ZMod 2] Bits (Fin n)
  | 0 => 0
  | n+1 => cyclicDiff n

/-- Lemma 9.4(2) (Uniform alternative over bases). The same alternative works at every basis. -/
def uniform (W : BinarySpace J) (H : Bits J →ₗ[ZMod 2] Bits (Fin n)) (k φ : ℕ) :=
  let Δ := (columnDiff n).comp H
  (∀ D, basis W D → sparseOnUnits W Δ D k ∨ laminarOnUnits W H D k) →
    (∀ D, basis W D → sparseOnUnits W Δ D k) ∨
    (∀ D, basis W D → laminarOnUnits W H D (k+φ+1))

/-- Lemma 9.5 (From samples to the whole chart). The sparse test on consecutive differences. -/
def sparseDiff (P : J → Bits (Fin (n+1))) (k : ℕ) :=
  spdLE (cyclicDiff n ∘ P) Set.univ k

/-- Lemma 9.5 (From samples to the whole chart). One of the two chart tests succeeds. -/
def alternative (P : J → Bits (Fin (n+1))) (k : ℕ) :=
  sparseDiff P k ∨ lmdLE P Set.univ k

end GroupOptimization.DeltaModularIP.Disk
