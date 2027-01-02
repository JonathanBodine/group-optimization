module

public import Challenges.DeltaModularIP.BinaryStructure
public import Challenges.DeltaModularIP.Regularity
public import Challenges.DeltaModularIP.Shared.Walls
public import Challenges.DeltaModularIP.Shared.Readouts

/-!
# Binary reductions, lift pairings, gluing and cut designations
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP.BinaryReduction

open Module Matrix Function GroupSFM.Machine
open scoped Classical

variable {E X O I : Type} {p n k : ℕ}

/-- Lemma 5.5 (Lipschitz bound) and Corollary 5.10 (Fano exclusion). A sum of m seven-element
blocks of the indicated kind. The zero-fold sum has empty ground set. A coordinate minor may
freely relabel the blocks. -/
inductive FanoSum (kind : BinarySpace (Fin 7) → Prop) :
    {X : Type} → BinarySpace X → ℕ → Prop where
  | zero : FanoSum kind (⊥ : BinarySpace Empty) 0
  | cons {X : Type} {U : BinarySpace (Fin 7)} {V : BinarySpace X} {m : ℕ}
      (block : kind U) (rest : FanoSum kind V m) : FanoSum kind (directSum U V) (m + 1)

/-- Theorem 5.6 (Sharp layer bound). The two seven-column blocks of A_* in paper order. -/
def witnessMatrix : Matrix (Fin 7) (Fin 14) ℤ :=
  !![ 1, 1, 0, 0, 1,  1, 0, -1, -1,  0,  0,  0,  0,  0
    ; 1, 0, 1, 0, 1,  0, 1, -1, -1,  0,  0,  0,  0,  0
    ;-1, 0, 0, 1, 0, -1, 1,  0,  0,  0,  0,  0,  0,  0
    ; 2, 0, 0, 0, 0,  0, 0, -1, -1, -1, -1,  0,  0,  0
    ; 0, 0, 0, 0, 0,  0, 0,  0,  1,  1,  0, -1,  0,  0
    ; 0, 0, 0, 0, 0,  0, 0,  0,  1,  0, -1,  0, -1,  0
    ; 0, 0, 0, 0, 0,  0, 0,  0,  0,  1,  1,  0,  0, -1]

/-- Remark 5.7. Replace the fourth row (index 3) by the first unit vector. -/
def replacedMatrix : Matrix (Fin 7) (Fin 14) ℤ :=
  witnessMatrix.updateRow 3 (Pi.single 0 1)

/-- Remark 5.7. Increasing column lists count each seven-element subset once. -/
def witnessBases : Finset (Fin 7 → Fin 14) :=
  ((Finset.univ : Finset (Fin 14)).powersetCard 7).attach.image fun J i ↦
    J.val.orderEmbOfFin (Finset.mem_powersetCard.mp J.property).2 i

section Pairing

variable [Fact p.Prime]

/-- Theorem 5.9 (Linking pairing). An integral lift has columns reducing to a basis of V. -/
def Lift (p : ℕ) [Fact p.Prime] (A : Matrix E (Fin n) ℤ)
    (V : Submodule (ZMod p) (E → ZMod p)) : Prop :=
  let B := A.map (Int.castRingHom (ZMod p))
  LinearIndependent (ZMod p) B.col ∧ Submodule.span (ZMod p) (Set.range B.col) = V

/-- Theorem 5.9 (Linking pairing). Record a cocycle by its unique coefficients t in
the reduced basis. -/
def cocycle (A : Matrix E (Fin n) ℤ) (t : Fin n → ZMod p) : E → ZMod p :=
  t ᵥ* Aᵀ.map (Int.castRingHom (ZMod p))

/-- Theorem 5.9 (Linking pairing). For a cycle x disjoint from the cocycle with coefficients t,
compute x̃ᵀ A t̃ / p modulo p. Each entry of x̃ᵀ A is divisible by p, so we divide before pairing
with t. The standard representatives of x vanish off its support. -/
def lk [Fintype E] (A : Matrix E (Fin n) ℤ) (x : E → ZMod p) (t : Fin n → ZMod p) : ZMod p :=
  t ⬝ᵥ (fun i ↦ (((Aᵀ *ᵥ (fun e ↦ ((x e).val : ℤ))) i / (p : ℤ) : ℤ) : ZMod p))

/-- Theorem 5.9 (Linking pairing). The supports of a cycle and a cocycle are disjoint. -/
def Apart (x y : E → ZMod p) : Prop := ∀ e, x e ≠ 0 → y e = 0

/-- Theorem 5.9 (Linking pairing). A triangular list has disjoint pairs on and above its diagonal,
nonzero diagonal pairings and zero pairings strictly above the diagonal. -/
structure TriangularList [Fintype E] (A : Matrix E (Fin n) ℤ)
    (x : Fin k → E → ZMod p) (t : Fin k → Fin n → ZMod p) : Prop where
  cycle : ∀ i, x i ∈ dual (Submodule.span (ZMod p)
    (Set.range (A.map (Int.castRingHom (ZMod p))).col))
  apart : ∀ i j, i ≤ j → Apart (x i) (cocycle A (t j))
  diagonal : ∀ i, lk A (x i) (t i) ≠ 0
  upper : ∀ i j, i < j → lk A (x i) (t j) = 0

/-- Theorem 5.9 (Linking pairing). Cross-disjointness also requires disjoint supports
below the diagonal. -/
structure CrossDisjointList [Fintype E] (A : Matrix E (Fin n) ℤ)
    (x : Fin k → E → ZMod p) (t : Fin k → Fin n → ZMod p) : Prop
    extends TriangularList A x t where
  cross : ∀ i j, Apart (x i) (cocycle A (t j))

/-- Theorem 5.9 (Linking pairing). Minimize the maximum triangular length over binary lifts. For
comparison with row bases, enumerate the lifts as transposes of row matrices. -/
def tri [Fintype E] (V : BinarySpace E) : ℕ :=
  sInf {m | ∃ (r : ℕ) (M : Matrix (Fin r) E ℤ), Lift 2 Mᵀ V ∧
    sSup {k : ℕ | ∃ (x : Fin k → E → ZMod 2) (t : Fin k → Fin r → ZMod 2),
      TriangularList Mᵀ x t} = m}

/-- Theorem 5.9 (Linking pairing). The corresponding minimum for cross-disjoint
triangular lists. -/
def triCross [Fintype E] (V : BinarySpace E) : ℕ :=
  sInf {m | ∃ (r : ℕ) (M : Matrix (Fin r) E ℤ), Lift 2 Mᵀ V ∧
    sSup {k : ℕ | ∃ (x : Fin k → E → ZMod 2) (t : Fin k → Fin r → ZMod 2),
      CrossDisjointList Mᵀ x t} = m}

/-- Theorem 5.9(1) (Linking pairing). Largest p-adic valuation of a nonzero maximal minor. -/
def maxExponent (p : ℕ) (A : Matrix E (Fin n) ℤ) : ℕ :=
  sSup {c | ∃ J : Fin n → E, magnitude Aᵀ J ≠ 0 ∧ padicValNat p (magnitude Aᵀ J) = c}

/-- Theorem 5.9(1) (Linking pairing). The selected independent rows span every prefix of cycle
supports using just the selected rows in that prefix. -/
def AdaptedRowBasis (A : Matrix E (Fin n) ℤ) (x : Fin k → E → ZMod p)
    (J : Fin n → E) : Prop :=
  (A.submatrix J id).det ≠ 0 ∧ ∀ j : Fin k,
    let S := ⋃ i ≤ j, support (x i)
    Submodule.span ℚ ((overQ A).row '' (Set.range J ∩ S)) =
      Submodule.span ℚ ((overQ A).row '' S)

/-- Theorem 5.9(2) (Linking pairing). The maps inject the cycle and cocycle spaces of the minor
into the original ones. On disjoint pairs they preserve disjointness and the pairing. -/
def RestrictsPairing [Fintype E] [Fintype X]
    (V : Submodule (ZMod p) (E → ZMod p)) (A : Matrix E (Fin n) ℤ)
    (W : Submodule (ZMod p) (X → ZMod p)) (B : Matrix X (Fin k) ℤ) : Prop :=
  ∃ (ι : dual W →ₗ[ZMod p] dual V) (ι' : W →ₗ[ZMod p] V),
    Injective ι ∧ Injective ι' ∧
    ∀ (x : dual W) (y : W) (s : Fin k → ZMod p) (t : Fin n → ZMod p),
      cocycle B s = y.val → cocycle A t = (ι' y).val → Apart x.val y.val →
        Apart (ι x).val (ι' y).val ∧ lk B x.val s = lk A (ι x).val t

/-- Theorem 5.9(3) (Linking pairing). A bilinear form on the full product agrees with
lk on its domain. -/
def BilinearOnDisjoint [Fintype E] (V : BinarySpace E) (A : Matrix E (Fin n) ℤ) : Prop :=
  ∃ b : dual V →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2,
    ∀ (x : dual V) (t : Fin n → ZMod 2), Apart x.val (cocycle A t) → lk A x.val t = b x t

/-- Theorem 5.9(4) (Linking pairing). Direct sum on disjoint copies of the
summands' ground sets. -/
def familySum {m : ℕ} {X : Fin m → Type} (V : ∀ i, BinarySpace (X i)) :
    BinarySpace (Σ i, X i) :=
  ⨅ i, (V i).comap (read (ZMod 2) (Sigma.mk i))

end Pairing

/-- Corollary 5.10 (Fano exclusion). The minor consists of m Fano or dual Fano blocks. Its
labelling is part of the coordinate minor witness. -/
def HasFanoPacking (V : BinarySpace E) (m : ℕ) (kind : BinarySpace (Fin 7) → Prop) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (W : BinarySpace X), CoordinateMinor V W ∧ FanoSum kind W m

/-- Corollary 5.10 (Fano exclusion). The Fano packing number permits both polarities
in a single sum. -/
def pack (V : BinarySpace E) : ℕ :=
  sSup {m | HasFanoPacking V m (fun U ↦ U = fano ∨ U = dual fano)}

/-- Proposition 6.1 (Sums). One new element copies coordinate f. -/
def parallelExtension (V : BinarySpace E) (f : E) : BinarySpace (E ⊕ Unit) :=
  V.map (read (ZMod 2) (Sum.elim id (fun _ ↦ f)))

/-- Proposition 6.1 (Sums). Every binary value occurs at a non-loop. -/
def Nonloop (V : BinarySpace E) (s : E) : Prop := ∀ a, ∃ x ∈ V, x s = a

/-- Proposition 6.1 (Sums). Match the two lists of coordinates, then drop both lists. -/
def glue (U : BinarySpace E) (V : BinarySpace X) (S : I → E) (S' : I → X) :
    BinarySpace (↥(Set.range S)ᶜ ⊕ ↥(Set.range S')ᶜ) :=
  let agreement := LinearMap.ker
    (read (ZMod 2) (Sum.inl ∘ S) - read (ZMod 2) (Sum.inr ∘ S'))
  (directSum U V ⊓ agreement).map (read (ZMod 2) (Sum.map Subtype.val Subtype.val))

/-- Lemma 6.2 (Attaching regular pieces). The old elements are shared, and the new elements carry
a tag for their piece. A word must satisfy the center and each local constraint. -/
def attached (V : BinarySpace E) (S : I → Set E) (B : I → Type)
    (V' : ∀ i, BinarySpace (↥(S i) ⊕ B i)) : BinarySpace (E ⊕ (Σ i, B i)) :=
  V.comap (read (ZMod 2) Sum.inl) ⊓
    ⨅ i, (V' i).comap (read (ZMod 2) (Sum.map Subtype.val (Sigma.mk i)))

end GroupOptimization.DeltaModularIP.BinaryReduction

namespace GroupOptimization.DeltaModularIP.BinaryTools

open Function Matrix Module

variable {E : Type} {n : ℕ}

variable {p : ℕ} [Fact p.Prime]

/-- Appendix B.1. The cocycles form the image of t ↦ Āt, where Ā is A reduced modulo p. The cycles
form its orthogonal complement. -/
def cocycles (p : ℕ) [Fact p.Prime] (A : Matrix E (Fin n) ℚ) :
    Submodule (ZMod p) (E → ZMod p) :=
  LinearMap.range (A.map (reduceRat p)).mulVecLin

/-- Appendix B.1. A lift over the local ring 𝒪 has entries with denominator prime to p. Its n
columns reduce to a basis of V, so V has dimension n. -/
def LocalLift (A : Matrix E (Fin n) ℚ) (V : Submodule (ZMod p) (E → ZMod p)) : Prop :=
  PrimeToDenominators p A ∧ LinearIndependent (ZMod p) (A.map (reduceRat p)).col ∧
    cocycles p A = V

/-- Appendix B.1. The parameter of a cocycle y is the unique t with Āt = y. Only values of the
inverse on the image of Ā are used. -/
def parameter (A : Matrix E (Fin n) ℚ) (y : E → ZMod p) : Fin n → ZMod p :=
  invFun (A.map (reduceRat p)).mulVec y

/-- Appendix B.1. A vector over 𝒪 lifting a given vector modulo p. -/
def VectorLift {I : Type} (z : I → ℚ) (x : I → ZMod p) : Prop :=
  ∀ i, (z i).den.Coprime p ∧ reduceRat p (z i) = x i

/-- Section 5.5 and Appendix B.1. The linking pairing of a cycle and a disjoint cocycle. Use the
least nonnegative representatives of x and the parameter t, so the lift of x vanishes off its
support. Divide in ℚ before reducing the quotient modulo p. -/
def lk [Fintype E] (A : Matrix E (Fin n) ℚ) (x y : E → ZMod p) : ZMod p :=
  let t := parameter A y
  let xLift : E → ℚ := fun e ↦ (x e).val
  let tLift : Fin n → ℚ := fun i ↦ (t i).val
  reduceRat p ((xLift ⬝ᵥ (A *ᵥ tLift)) / p)

end GroupOptimization.DeltaModularIP.BinaryTools

namespace GroupOptimization.DeltaModularIP

/-- Definition 6.9(3) (Graphic amalgams, frames and compressions), (B.9)–(B.10) and Appendix
D.7, Step 7. The physical labels Eᵢ of device i are the fiber of its tag. Untouched coordinates
have tag `none`. -/
def Compression.deviceSet {E F : Type} (D : Compression E F) (i : Fin D.count) : Set E :=
  D.tag ⁻¹' {some i}

namespace Reduction

open Module Function
open scoped Classical

variable {E C F T : Type}

export Compression (deviceSet)

/-- B.5, columns and connectivity. The column of e is the coordinate functional xₑ on V. -/
def column (V : BinarySpace E) (e : E) : Dual (ZMod 2) V :=
  (LinearMap.proj e).comp V.subtype

/-- B.5. The span of the coordinate functionals xₑ for e ∈ X is the image of the dual of
restriction to X. -/
def columnSpan (V : BinarySpace E) (X : Set E) : Submodule (ZMod 2) (Dual (ZMod 2) V) :=
  LinearMap.range ((read (ZMod 2) (Subtype.val : X → E)).comp V.subtype).dualMap

/-- Equation (B.2). Boundary space of a shore. Its nonzero members are the directions. -/
def bd (V : BinarySpace E) (X : Set E) := columnSpan V X ⊓ columnSpan V Xᶜ

/-- B.5.1. A small-side designation for cuts of order at most ν. The `single` field is
unconditional. Singletons have order at most one, so the positive bounds in Lemma B.10 and Claim
B.K include them. For ν ≥ 1, restricting `small` to `fun X ↦ conn V X ≤ ν ∧ small X` gives the
`SmallSideDesignation` of Section 6.3 at order ν + 1. -/
structure Designation (V : BinarySpace E) (ν : ℕ) (small : Set E → Prop) : Prop where
  orient : ∀ X, conn V X ≤ ν → (small X ↔ ¬ small Xᶜ)
  avoid : ∀ X Y Z, conn V X ≤ ν → conn V Y ≤ ν → conn V Z ≤ ν →
    small X → small Y → small Z → X ∪ Y ∪ Z ≠ Set.univ
  single : ∀ e, small {e}

/-- Lemma B.12 (Six-element parcels). The graph of Section 8 with edge labels E listed before
vertices T. Loops and parallel edges are allowed in a graphic representation. -/
abbrev Graph (E T : Type) := Disk.Graph T E

/-- Lemma B.12 (Six-element parcels). The graphic space consists of the differences of potentials,
which are sums over 𝔽₂. The cographic space is its dual. -/
abbrev Graph.cut (H : Graph E T) : BinarySpace E := Disk.Graph.cut H

/-- Lemma B.12 (Six-element parcels). Simplicity in the cographic case excludes loops and repeated
unordered endpoint pairs. -/
def Graph.Simple (H : Graph E T) : Prop :=
  (∀ e, H.tail e ≠ H.head e) ∧ Injective (fun e ↦ s(H.tail e, H.head e))

/-- Lemma B.12 (Six-element parcels). The range of `t` equals the full set of edges incident to
some vertex v. For a selected triple, `DisjointTriples` supplies injectivity of `t`, so these are
three distinct edges. In a simple graph, v then has degree three. -/
def Graph.Star (H : Graph E T) (t : Fin 3 → E) : Prop :=
  ∃ v, Set.range t = {e | H.tail e = v ∨ H.head e = v}

/-- Equation (B.6). Vertices incident to edges in X. -/
def Graph.touches (H : Graph E T) (X : Set E) : Set T :=
  {v | ∃ e ∈ X, H.tail e = v ∨ H.head e = v}

/-- Equation (B.6). Vertices incident to edges of both shores. -/
def Graph.boundary (H : Graph E T) (X : Set E) := H.touches X ∩ H.touches Xᶜ

/-- Lemma B.13 (Selected bad blocks) and Theorem 6.10(1) (Reduction theorem). The class 𝒦ₐ bounds
distance to regularity on all internally four-connected coordinate minors. -/
def InternalBound (V : BinarySpace E) (a : ℕ) : Prop :=
  ∀ {F : Type} [Fintype F] (W : BinarySpace F), CoordinateMinor V W →
    InternallyFourConnected W → dreg W ≤ a

/-- Lemma B.15 (Elementary estimates). In a coordinate minor on F the original labels are
retained. The pins Q are disjoint from F and other missing elements are deleted. -/
def MinorOn (V : BinarySpace E) (F : Set E) (W : BinarySpace F) : Prop :=
  ∃ (D : Set E) (h : F ⊆ D), W = (sect V D).map (read (ZMod 2) (Set.inclusion h))

end Reduction

end GroupOptimization.DeltaModularIP
