module

public import Mathlib
public import Challenges.GroupConstrainedIP.MatrixPromises
public import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-!
# Rank-order minors and spaces over a field (Sections 1 and 2)

The coordinate operations and absolute minors follow the fixed-Δ definitions in
`GeneralDeltaChallenges.Binary`, `Cap`, `Regularity`, `Replication` and `Saturation`.
For signed minors we keep the choice of basis explicit.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module

variable {E X I K : Type} [Field K] {r : ℕ}

/-- Section 1. Δ(A) is the largest magnitude of a minor of order rank(A).
Lists with repeated indices add only zeros. -/
def rankMinorMax [Fintype I] [Fintype E] (A : Matrix I E ℤ) : ℕ :=
  let s := (overQ A).rank
  Finset.univ.sup fun rows : Fin s → I ↦
    Finset.univ.sup fun cols : Fin s → E ↦ (A.submatrix rows cols).det.natAbs

/-- Theorem 1.1 (Δ-modular integer programming). Bound every minor of order rank over ℚ,
including the empty minor at rank zero. There is no restriction on smaller minors. -/
abbrev DeltaModular [Fintype I] [Fintype E] (A : Matrix I E ℤ) (Δ : ℕ) :=
  IP.RankMinors A Δ

/-- Section 1. Total unimodularity means that every square minor is 0 or ±1. -/
abbrev TU (T : Matrix I E ℤ) := T.IsTotallyUnimodular

/-- Section 2.1. A rational space on E. -/
abbrev RationalSpace (E : Type) := Submodule ℚ (E → ℚ)

/-- Section 2.1. A binary space on E. -/
abbrev BinarySpace (E : Type) := Submodule (ZMod 2) (E → ZMod 2)

/-- Section 2.1. The rational row space of an integral matrix. -/
def row (M : Matrix I E ℤ) : RationalSpace E :=
  Submodule.span ℚ (Set.range (overQ M).row)

/-- Sections 1 and 4. The substitution y = Ax uses the rational column space. -/
def columnSpace (A : Matrix I E ℤ) : RationalSpace I := row Aᵀ

/-- Section 2.1. The kernel over ℚ of a system of integral equations. -/
def kernel [Fintype E] (M : Matrix I E ℤ) : RationalSpace E :=
  LinearMap.ker (overQ M).mulVecLin

/-- Section 2.1. The columns of Φ are a rational basis, with no lattice condition. -/
def BasisMatrix (Φ : Matrix E I ℚ) (L : RationalSpace E) : Prop :=
  LinearIndependent ℚ Φ.col ∧ Submodule.span ℚ (Set.range Φ.col) = L

/-- Sections 1.4 and 2.1. An integral basis matrix for L in the input convention. -/
def IntegralBasis (Φ : Matrix E I ℤ) (L : RationalSpace E) : Prop :=
  BasisMatrix (overQ Φ) L

/-- Section 2.1. Reduce the rows themselves modulo two and take their span. -/
def row₂ (T : Matrix I E ℤ) : BinarySpace E :=
  Submodule.span (ZMod 2) (Set.range (T.map (Int.castRingHom (ZMod 2))).row)

/-- Section 2.1. Read the coordinates indexed by X in the order given by f. -/
def read (K : Type) [Semiring K] (f : X → E) : (E → K) →ₗ[K] (X → K) where
  toFun y i := y (f i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Section 2.1. Project onto the surviving coordinate set S. -/
def proj (L : Submodule K (E → K)) (S : Set E) : Submodule K (S → K) :=
  L.map (read K Subtype.val)

/-- Section 2.1. Set the coordinates outside S to zero before projecting onto S. -/
def sect (L : Submodule K (E → K)) (S : Set E) : Submodule K (S → K) :=
  proj (L ⊓ LinearMap.ker (read K (Subtype.val : ↥(Sᶜ) → E))) S

/-- Section 2.1. Pin Y to zero, then keep just the coordinates enumerated by the
embedding of X. The embedding allows any numbering of the surviving columns. -/
def CoordinateMinor (L : Submodule K (E → K)) (V : Submodule K (X → K)) : Prop :=
  ∃ (Y : Set E) (f : X ↪ ↥(Yᶜ)), (sect L Yᶜ).map (read K f) = V

/-- Section 2.1. Orthogonal complement for the standard bilinear form, also over 𝔽₂. -/
def dual [Fintype E] (L : Submodule K (E → K)) : Submodule K (E → K) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K) L

/-- Section 2.1. Connectivity is the dimension lost from projection to section. -/
def conn (L : Submodule K (E → K)) (S : Set E) : ℕ :=
  finrank K (proj L S) - finrank K (sect L S)

/-- Lemma 2.1 (Distances). For finite-dimensional spaces, the larger
codimension of the intersection. The finite ground set ensures finite
dimension. Infinite-dimensional spaces have finrank zero. -/
def dist (U V : Submodule K (E → K)) : ℕ :=
  max (finrank K U) (finrank K V) - finrank K ↥(U ⊓ V)

/-- Lemma 2.1 (Distances). Symmetric distance adds the two codimensions of the intersection. -/
def dsym (U V : Submodule K (E → K)) : ℕ :=
  (finrank K U - finrank K ↥(U ⊓ V)) + (finrank K V - finrank K ↥(V ⊓ U))

/-- Lemma 2.1 (Distances). Independent choices on disjoint coordinate sets E and X. -/
def directSum (U : Submodule K (E → K)) (V : Submodule K (X → K)) :
    Submodule K (E ⊕ X → K) :=
  U.comap (read K Sum.inl) ⊓ V.comap (read K Sum.inr)

/-- Sections 2 and 4. Reassemble independent choices on complementary parts of E. -/
def cutSum (S : Set E) (U : Submodule K (S → K)) (V : Submodule K (↥(Sᶜ) → K)) :
    Submodule K (E → K) :=
  U.comap (read K Subtype.val) ⊓ V.comap (read K Subtype.val)

/-- Lemma 2.2 (Regular spaces). A regular binary space is the binary row space of a TU matrix. -/
def Regular (V : BinarySpace E) : Prop :=
  ∃ (r : ℕ) (T : Matrix (Fin r) E ℤ), TU T ∧ row₂ T = V

/-- Lemma 2.2 (Regular spaces). Distance to the nearest regular binary space on the same labels. -/
def dreg (V : BinarySpace E) : ℕ :=
  sInf {k : ℕ | ∃ R, Regular R ∧ dist V R = k}

/-- Section 2, notation for Part II. Symmetric distance to regularity. -/
def sdreg (V : BinarySpace E) : ℕ :=
  sInf {k : ℕ | ∃ R, Regular R ∧ dsym V R = k}

section

variable [Fintype E]

/-- Section 2.2. Magnitude of a full minor in row-basis notation (Section 10).
The ordered list J may repeat coordinates. -/
def magnitude (M : Matrix (Fin r) E ℤ) (J : Fin r → E) :=
  (M.submatrix id J).det.natAbs

/-- Section 2.2. Positive gcd of the full minors of a basis written in rows. -/
def content (M : Matrix (Fin r) E ℤ) := Finset.univ.gcd (magnitude M)

/-- Section 2.2. The signed normalized minor π on J, oriented by the integral
column basis Φ. The empty determinant and its gcd are both one. -/
def π (Φ : Matrix E (Fin r) ℤ) (J : Fin r → E) : ℤ :=
  (Φ.submatrix J id).det / (content Φᵀ : ℤ)

/-- Section 2.2. Absolute normalized minor, using a row basis M = Φᵀ. -/
def absMinor (M : Matrix (Fin r) E ℤ) (J : Fin r → E) : ℕ :=
  magnitude M J / content M

/-- Section 2.2 and Theorem B (Approximation by TU blocks coupled through a
signed graph), part (i). Nonzero absolute normalized minors of L. Allowing any
integral basis removes the common choice of orientation. -/
def spectrum (L : RationalSpace E) : Set ℕ :=
  {d | ∃ (r : ℕ) (M : Matrix (Fin r) E ℤ), IntegralBasis Mᵀ L ∧
    d ≠ 0 ∧ ∃ J, absMinor M J = d}

/-- Section 2.2. The maximal-minor ratio, equal to one also in dimension zero. -/
def μ (L : RationalSpace E) : ℕ := sSup (spectrum L)

end

/-- Section 2.2. The full lattice of integral points of L. -/
def lattice (L : RationalSpace E) : Submodule ℤ (E → ℤ) where
  carrier := {z | (fun i ↦ (z i : ℚ)) ∈ L}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
    exact L.zero_mem
  add_mem' := by
    intro x y hx hy
    simpa [Pi.add_def] using L.add_mem hx hy
  smul_mem' := by
    intro a x hx
    simpa [Pi.smul_def] using L.smul_mem (a : ℚ) hx

/-- Lemma 2.3 (Lattice bases and duality). A basis of the lattice
generates *all* integral points over ℤ. -/
def LatticeBasis (Φ : Matrix E I ℤ) (L : RationalSpace E) : Prop :=
  LinearIndependent ℤ Φ.col ∧ Submodule.span ℤ (Set.range Φ.col) = lattice L

/-- Lemma 2.5 (Projections, sections and reduction modulo a prime).
Reduce the full lattice modulo p. In applications p is prime. -/
def reduction (p : ℕ) (L : RationalSpace E) : Submodule (ZMod p) (E → ZMod p) where
  carrier := {x | ∃ z ∈ lattice L, (fun i ↦ (z i : ZMod p)) = x}
  zero_mem' := ⟨0, (lattice L).zero_mem, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, (lattice L).add_mem hx hy, by ext; simp⟩
  smul_mem' := by
    rintro a _ ⟨x, hx, rfl⟩
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨b • x, (lattice L).smul_mem b hx, by ext; simp⟩

/-- Section 2.2. Binary reduction of L, including all integral points before reduction. -/
def bin (L : RationalSpace E) : BinarySpace E := reduction 2 L

section

variable [Fintype E]

/-- Sections 1.4 and 2.2. Primitive integral vector of L with minimal nonempty support. -/
def Circuit (L : RationalSpace E) (z : E → ℤ) : Prop :=
  GroupConstrainedIP.CircuitIn (fun x i ↦ (x i : ℚ)) L z

end

/-- Section 2.2. A chart is a basis matrix equal to the identity on the selected rows. -/
def Chart [DecidableEq I] (L : RationalSpace E) (J : I → E) (Φ : Matrix E I ℚ) : Prop :=
  BasisMatrix Φ L ∧ Φ.submatrix J id = 1

/-- Section 2.2. Projection to a basis set is bijective. -/
def BasisSet (L : RationalSpace E) (S : Set E) : Prop :=
  Function.Bijective (fun y : L ↦ fun i : S ↦ y.val i)

/-- Lemma 2.5(ii) (Projections, sections and reduction modulo a prime).
The entrywise reduction of a chart whose denominators are prime to p. The
domain condition is recorded separately to apply to whole matrices. -/
def reduceRat (p : ℕ) [Fact p.Prime] (x : ℚ) : ZMod p := (x.num : ZMod p) / x.den

/-- Lemma 2.5(ii) (Projections, sections and reduction modulo a prime).
Every entry of the chart can be reduced modulo p. -/
def PrimeToDenominators (p : ℕ) (Φ : Matrix E I ℚ) : Prop :=
  ∀ i j, Nat.Coprime (Φ i j).den p

/-- Lemma 2.5 (Projections, sections and reduction modulo a prime). The
index ιₓ of the projected lattice in the saturated projection. -/
def projectionIndex (L : RationalSpace E) (X : Set E) : ℕ :=
  let image := (lattice L).map (read ℤ (Subtype.val : X → E))
  image.toAddSubgroup.relIndex (lattice (proj L X)).toAddSubgroup

/-- Lemma 2.6 (Intersections and sums). The index ι of the sum of lattices in the lattice of the
sum. -/
def sumIndex (L U : RationalSpace E) : ℕ :=
  (lattice L ⊔ lattice U).toAddSubgroup.relIndex (lattice (L ⊔ U)).toAddSubgroup

end GroupOptimization.DeltaModularIP
