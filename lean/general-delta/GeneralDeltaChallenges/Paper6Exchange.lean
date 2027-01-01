import Challenges.GroupConstrainedIP.Lemmas.LinearData

/-! # Lemma 6.2, abelian exchange and concave proximity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Circuits

variable {m n : ℕ} {G : Type} [AddCommGroup G]

/-- A diagonal block, with the two zero rectangles specified independently.
Rows and columns may be permuted. -/
structure DiagonalBlock (A : Mat ℤ m n) (Δ : ℕ) where
  r : ℕ
  s : ℕ
  R : Fin r ↪ Fin m
  C : Fin s ↪ Fin n
  pos : 0 < s
  right : ∀ i j, j ∉ Set.range C → A (R i) j = 0
  below : ∀ i j, i ∉ Set.range R → A i (C j) = 0
  full : LinearIndependent ℝ (realMat (A.submatrix R C)).col
  minors : ∀ f : Fin s → Fin r, ((A.submatrix R C).submatrix f id).det.natAbs ≤ Δ

/-- We only need a diagonal block through each row. In particular the
hypothesis includes any block diagonal matrix of the lemma, with no cap
imposed on products of determinants from different blocks. -/
structure BlockBound (A : Mat ℤ m n) (Δ : ℕ) : Prop where
  pos : 0 < n
  full : LinearIndependent ℝ (realMat A).col
  cover : ∀ i, ∃ B : DiagonalBlock A Δ, i ∈ Set.range B.R

def Near (A : Mat ℤ m n) (Δ : ℕ) (φ : Vec ℤ n →+ G)
    (v : Vec ℝ n) (z : Vec ℤ n) : Prop :=
  ∀ i, |(realMat A *ᵥ (intVec ℝ z - v)) i| <
    (((n + Nat.card φ.range - 1 : ℕ) : ℝ) * Δ)

def GoodExchange (A : Mat ℤ m n) (Δ : ℕ) (φ : Vec ℤ n →+ G)
    (v : Vec ℝ n) (z h : Vec ℤ n) : Prop :=
  φ h = 0 ∧ Near A Δ φ v (z-h) ∧
    ∀ i, let J := Set.uIcc ((realMat A *ᵥ v) i) ((realMat A *ᵥ intVec ℝ z) i)
         (realMat A *ᵥ (v + intVec ℝ h)) i ∈ J ∧
         (realMat A *ᵥ intVec ℝ (z-h)) i ∈ J

def RealExchange : Prop :=
  ∀ {m n Δ : ℕ} (A : Mat ℤ m n), BlockBound A Δ →
    ∀ {G : Type} [AddCommGroup G] [Finite G] (φ : Vec ℤ n →+ G)
      (v : Vec ℝ n) (z : Vec ℤ n), ∃ h, GoodExchange A Δ φ v z h

/-- The table and labels of a homomorphism on the standard basis.
There is no target in this task. -/
def labelInput (L : Labelling.{0} n) : Value :=
  .pair (.fixedTable L.e) (.labels L.e L.γ)

/-- The displayed blocks of the input matrix, indexed by row.
Only row and column lists are supplied. -/
structure Covering (A : Mat ℤ m n) (Δ : ℕ) where
  block : Fin m → DiagonalBlock A Δ
  through : ∀ i, i ∈ Set.range (block i).R

def Covering.data {Δ : ℕ} {A : Mat ℤ m n} (C : Covering A Δ) : Value :=
  .vec m fun i ↦ .pair (.vec (C.block i).r fun j ↦ .idx ((C.block i).R j).val)
    (.vec (C.block i).s fun j ↦ .idx ((C.block i).C j).val)

def exchangeInput {Δ : ℕ} {A : Mat ℤ m n} (C : Covering A Δ)
    (L : Labelling.{0} n) (v : Fractions n) (z : Vec ℤ n) : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (labelInput L) (.pair C.data
    (.pair (.integerMatrix A) (.pair (.fractions v) (.integerVector z)))))

/-- The machine is uniform over the group, matrix and determinant bound.
We supply the block structure in the displayed diagonal representation.
There is no dependence on the number or sizes of the individual blocks
beyond the total dimensions. -/
def RationalExchange : Prop :=
  ∃ (p : ICode) (d e : ℕ), ∀ {m n Δ : ℕ} (A : Mat ℤ m n), BlockBound A Δ →
    ∀ (C : Covering A Δ) (L : Labelling.{0} n) (φ : Vec ℤ n →+ L.G), (∀ x, φ x = evaluate L.γ x) →
    ∀ (v : Fractions n) (z : Vec ℤ n),
    Runs p d e (m+n+L.m) (exchangeInput C L v z)
      fun out ↦ ∃ h, out = .integerVector h ∧ GoodExchange A Δ φ (ratVec ℝ v.val) z h

def reward (A : Mat ℤ m n) (c : Vec ℝ n) (f : Fin m → ℝ → ℝ) (x : Vec ℝ n) : ℝ :=
  c ⬝ᵥ x + ∑ i, f i ((realMat A *ᵥ x) i)

/-- Intervals may have either or both endpoints infinite. -/
def ConcaveProximity : Prop :=
  ∀ {m n Δ : ℕ} (A : Mat ℤ m n), BlockBound A Δ →
    ∀ {G : Type} [AddCommGroup G] [Finite G] (φ : Vec ℤ n →+ G) (α : G)
      (S : Fin m → Set ℝ), (∀ i, Set.OrdConnected (S i)) →
    ∀ (c : Vec ℝ n) (f : Fin m → ℝ → ℝ), (∀ i, ConcaveOn ℝ Set.univ (f i)) →
    let P := fun x ↦ ∀ i, (realMat A *ᵥ x) i ∈ S i
    let F := reward A c f
    let Y := fun z ↦ P (intVec ℝ z) ∧ φ z = α
    ∀ v, P v → (∀ x, P x → F x ≤ F v) → (∃ z, Y z) →
      ∃ z, Y z ∧ (∀ y, Y y → F (intVec ℝ y) ≤ F (intVec ℝ z)) ∧ Near A Δ φ v z

/-- All assertions of Lemma 6.2. -/
def ExchangeAndProximity : Prop := RealExchange ∧ RationalExchange ∧ ConcaveProximity

end GroupOptimization.GeneralDeltaIP.Paper.S6
