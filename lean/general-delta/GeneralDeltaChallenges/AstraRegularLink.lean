import GeneralDeltaChallenges.AstraRegularPacking
import Mathlib.Data.Nat.PadicValNat

/-! # The four linking assertions of 5.9, with lifts transposed -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Link

open Matrix Submodule

variable {p : ℕ} [Fact p.Prime] {ι : Type} {r k : ℕ}

def space (p : ℕ) [Fact p.Prime] (A : Matrix (Fin r) ι ℤ) :=
  span (ZMod p) (Set.range (A.map (Int.castRingHom (ZMod p))).row)

/-- An integral lift of a basis of the space on the same labels. -/
def Lifts (A : Matrix (Fin r) ι ℤ) (U : Submodule (ZMod p) (ι → ZMod p)) : Prop :=
  LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row ∧ space p A = U

/-- Word read by a row parameter. -/
def cocycle (A : Matrix (Fin r) ι ℤ) (t : Fin r → ZMod p) : ι → ZMod p :=
  t ᵥ* A.map (Int.castRingHom (ZMod p))

/-- Disjoint supports, with the vanishing condition on the second word. -/
def Apart (x y : ι → ZMod p) : Prop := ∀ e, x e ≠ 0 → y e = 0

/-- The integral representative with entries in [0,p). -/
def digits (x : ι → ZMod p) : ι → ℤ := fun e => (x e).val

variable [Fintype ι]

/-- For a cycle all entries of the matrix product vanish modulo p. -/
def quotient (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod p) : Fin r → ℤ :=
  fun i => (A *ᵥ digits x) i / p

/-- The pairing is used on a cycle and a disjoint cocycle. Its formula is
total to simplify restrictions to rectangles of disjoint pairs. -/
def pairing (A : Matrix (Fin r) ι ℤ) (x : ι → ZMod p) (t : Fin r → ZMod p) : ZMod p :=
  t ⬝ᵥ (fun i => (quotient A x i : ZMod p))

/-- A length-`k` triangular list on a fixed lift. -/
structure IsList (A : Matrix (Fin r) ι ℤ)
    (x : Fin k → ι → ZMod p) (t : Fin k → Fin r → ZMod p) : Prop where
  cycle : ∀ i, x i ∈ Binary.dual (space p A)
  apart : ∀ i j, i ≤ j → Apart (x i) (cocycle A (t j))
  diagonal : ∀ i, pairing A (x i) (t i) ≠ 0
  upper : ∀ i j, i < j → pairing A (x i) (t j) = 0

/-- Union of the supports of the first `n` words. -/
def initialSupport (x : Fin k → ι → ZMod p) (n : ℕ) : Set ι :=
  {e | ∃ i, i.val < n ∧ x i e ≠ 0}

/-- The selected columns in each initial support span all columns there
over the rationals. No assumption of nonsingularity modulo p is imposed. -/
structure Adapted (A : Matrix (Fin r) ι ℤ)
    (x : Fin k → ι → ZMod p) (I : Fin r → ι) : Prop where
  nonsingular : (A.submatrix id I).det ≠ 0
  covers : ∀ j : Fin k, ∀ e ∈ initialSupport x (j.val + 1),
    (A.map (Int.castRingHom ℚ)).col e ∈
      span ℚ (((A.map (Int.castRingHom ℚ)).col ∘ I) '' (I ⁻¹' initialSupport x (j.val + 1)))

open Binary Function

/-- Every adapted basis and the maximum nonzero determinant valuation. -/
def Valuation : Prop :=
  ∀ {p r k : ℕ} [Fact p.Prime] {E : Type} [Fintype E] (A : Matrix (Fin r) E ℤ)
    (U : Submodule (ZMod p) (E → ZMod p)) (x : Fin k → E → ZMod p)
    (t : Fin k → Fin r → ZMod p), Lifts A U → IsList A x t →
    (∀ I, Adapted A x I → p^k ∣ Cap.magnitude A I) ∧
    ∃ I, Adapted A x I ∧ k ≤ padicValNat p (Cap.magnitude A I)

/-- Maps on cycles and parameters of cocycles. Both are given by
linear injections on the whole ambient spaces. -/
def Transfer : Prop :=
  ∀ {p r : ℕ} [Fact p.Prime] {E F : Type} [Fintype E] [Fintype F]
    (A : Matrix (Fin r) E ℤ) (U : Submodule (ZMod p) (E → ZMod p))
    (V : Submodule (ZMod p) (F → ZMod p)), Lifts A U → HasMinor U V →
    ∃ (s : ℕ) (B : Matrix (Fin s) F ℤ) (X : (F → ZMod p) →ₗ[ZMod p] (E → ZMod p))
      (T : (Fin s → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p)),
      Lifts B V ∧ Injective X ∧ Injective T ∧ Injective (cocycle A ∘ T) ∧
      ∀ x ∈ dual V, X x ∈ dual U ∧ ∀ t, Apart x (cocycle B t) →
        Apart (X x) (cocycle A (T t)) ∧ pairing A (X x) (T t) = pairing B x t

open Relations

/-- Restriction to the cycles is equivalent to restriction of a bilinear
form on the ambient spaces, since subspaces have complements. -/
def Extension : Prop :=
  ∀ {E : Type} [Fintype E] {r : ℕ} (A : Matrix (Fin r) E ℤ) (U : Space E),
    Triangular.Lifts A U →
      (Regular U ↔ ∃ b : (dual U) →ₗ[ZMod 2] (Bits (Fin r) →ₗ[ZMod 2] ZMod 2),
        ∀ x : dual U, ∀ t, Triangular.Apart x.val (Triangular.cocycle A t) →
          Triangular.pairing A x.val t = b x t)

open Triangular in
def Laws : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E), sigma U ≤ tau U ∧
    (sigma U = 0 ↔ Regular U) ∧ (tau U = 0 ↔ Regular U) ∧
    (∀ t, NonregularSum U t → t ≤ tau U) ∧
    ∀ {F : Type} [Fintype F] (V : Space F),
      (Minor U V → sigma V ≤ sigma U ∧ tau V ≤ tau U) ∧
      sigma (directSum U V) = sigma U + sigma V

def Linking : Prop := Valuation ∧ Transfer ∧ Extension ∧ Laws

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Link
