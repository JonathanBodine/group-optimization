import GroupOptimization.Statements.SignedSums

/-! # B.P, exposing a mixed column by lower-row pivots

The standard form records the original labels, bases and preserved
invariants as in the CutBlocks certificate of Paper I. -/

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Lower

open Matrix SignedSums

variable {m r : ℕ} {I J : Type}

/-- Split the label type into the elements selected by a mask and the other labels. -/
def partitionEquiv {n : ℕ} (X : Finset (Fin n)) : ↥X ⊕ ↥(Xᶜ) ≃ Fin n where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun j := if h : j ∈ X then .inl ⟨j, h⟩ else .inr ⟨j, Finset.mem_compl.mpr h⟩
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · simp [hi]
    · simp [Finset.mem_compl.mp hi]
  right_inv j := by by_cases hj : j ∈ X <;> simp [hj]

/-- Recover the original labels on a partitioned matrix. -/
def oldTable {I : Type} (X : Finset (Fin m)) (B : Matrix I (↥X ⊕ ↥(Xᶜ)) ℤ) :
    Matrix I (Fin m) ℤ := B.submatrix id (partitionEquiv X).symm

/-- The complete normal form uses only original column labels and unit basis
columns. The rank of the mixed block is the exact cut connectivity. -/
structure CutBlocks (A : Matrix (Fin r) (Fin m) ℤ) (M : Matroid (Fin m))
    (X : Finset (Fin m)) where
  topSize : ℕ
  bottomSize : ℕ
  D : Matrix (Fin topSize) ↥X ℤ
  C : Matrix (Fin topSize) ↥(Xᶜ) ℤ
  E : Matrix (Fin bottomSize) ↥(Xᶜ) ℤ
  xBasis : Fin topSize → ↥X
  yBasis : Fin bottomSize → ↥(Xᶜ)
  d_units : D.submatrix id xBasis = 1
  c_zero : C.submatrix id yBasis = 0
  e_units : E.submatrix id yBasis = 1
  tu : Polyhedra.TotallyUnimodular (fromBlocks D C 0 E)
  groundRank : BinaryMatroids.rank M M.E = topSize + bottomSize
  ranks : ∀ (Z : Set (Fin m)) [Fintype Z], BinaryMatroids.rank M Z =
    (((oldTable X (fromBlocks D C 0 E)).map (Int.castRingHom ℚ)).submatrix id
      (Subtype.val : Z → Fin m)).rank
  cutRank : (C.map (Int.castRingHom ℚ)).rank = BinaryMatroids.connectivity M X
  kernel : ∀ z : Fin m → ℤ, A *ᵥ z = 0 ↔
    D *ᵥ (fun j ↦ z j.val) + C *ᵥ (fun j ↦ z j.val) = 0 ∧ E *ᵥ (fun j ↦ z j.val) = 0
  binary_kernel : ∀ z : Fin m → ZMod 2, (A.map (Int.castRingHom (ZMod 2))) *ᵥ z = 0 ↔
    (D.map (Int.castRingHom (ZMod 2))) *ᵥ (fun j ↦ z j.val) +
    (C.map (Int.castRingHom (ZMod 2))) *ᵥ (fun j ↦ z j.val) = 0 ∧
    (E.map (Int.castRingHom (ZMod 2))) *ᵥ (fun j ↦ z j.val) = 0

def pivoted [DecidableEq I] (Q : Matrix I J ℤ) (k : I) (j : J) :
    Matrix I J ℤ := fun i l ↦
  if i = k then Q k j * Q k l else Q i l - Q i j * Q k j * Q k l


def step {p q : ℕ} {X Y : Type}
    (Q R : Matrix (Fin p ⊕ Fin q) (X ⊕ Y) ℤ) :=
  ∃ (i : Fin q) (j : Y), Q (.inr i) (.inr j) ≠ 0 ∧ R = pivoted Q (.inr i) (.inr j)

/-- V denotes the ternary coordinate array J of the two-column basis U.
The proof works with any ternary two-row factorization. -/
def Expose : Prop :=
  ∀ {m r : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {M : Matroid (Fin m)}
    {X : Finset (Fin m)} (B : CutBlocks A M X), M.E = Set.univ →
    ∀ S, VirtualSeparators M S → ThreeSeparation M S X →
    ∀ (U : Matrix (Fin B.topSize) (Fin 2) ℤ) (V : Matrix (Fin 2) ↥Xᶜ ℤ),
    B.C = U * V → (∀ i j, Polyhedra.Ternary (V i j)) →
    ∃ C E, Relation.ReflTransGen step (fromBlocks B.D B.C 0 B.E) (fromBlocks B.D C 0 E) ∧
      (fromBlocks B.D C 0 E).IsTotallyUnimodular ∧
      ∃ (j : ↥Xᶜ) (a η : ℤˣ), ∀ i, C i j = (a : ℤ) * (U i 0 + (η : ℤ) * U i 1)

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Lower
