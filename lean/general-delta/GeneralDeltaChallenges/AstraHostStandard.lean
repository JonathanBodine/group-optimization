import GeneralDeltaChallenges.AstraHostCut

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

/-! # Appendix F.1. Unimodular bases, circuits and binary reduction -/

open Circuits Function

variable {p n : ℕ}

def UnitColumns (M : Matrix (Fin p) (Fin n) ℤ) := ∃ I : Fin p → Fin n, M.submatrix id I = 1

def FullMinors : Prop :=
  ∀ {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℤ), UnitColumns M →
    (∀ J : Fin p → Fin n, (M.submatrix id J).det ∈ Set.range SignType.cast) →
      M.IsTotallyUnimodular

def Fundamental : Prop :=
  ∀ {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℤ), M.IsTotallyUnimodular →
    (∀ B : Fin p → Fin n, (M.submatrix id B).det ≠ 0 →
      IsUnit (M.submatrix id B).det ∧ ((M.submatrix id B)⁻¹ * M).IsTotallyUnimodular ∧
      ∀ f ∉ Set.range B, ∃ z, Circuit (null M) z ∧ z f = 1 ∧
        support z ⊆ insert f (Set.range B) ∧ (∀ i, |z i| ≤ 1) ∧
        (∀ y : Fin n → ℚ, overQ M *ᵥ y = 0 → support y ⊆ insert f (Set.range B) →
          y = y f • (fun j ↦ (z j : ℚ))) ∧
        ∀ y, Circuit (null M) y → support y ⊆ insert f (Set.range B) → y = z ∨ y = -z) ∧
    (LinearIndependent ℚ (overQ M).row → ∀ z, Circuit (null M) z → ∀ f ∈ support z,
      ∃ B : Fin p → Fin n, (M.submatrix id B).det ≠ 0 ∧ f ∉ Set.range B ∧
        support z ⊆ insert f (Set.range B))

def Incidence : Prop :=
  ∀ {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℤ), (∀ i j, |M i j| ≤ 1) →
    (∀ j i k, M i j = 1 → M k j = 1 → i = k) →
    (∀ j i k, M i j = -1 → M k j = -1 → i = k) → M.IsTotallyUnimodular

def red (M : Matrix (Fin p) (Fin n) ℤ) := M.map (Int.castRingHom (ZMod 2))

/-- An independent pair with a third column in their span using both
coefficients nontrivially is a three-element circuit. -/
def Triple (M : Matrix (Fin p) (Fin n) ℤ) (i j k : Fin n) :=
  LinearIndependent ℚ ![(overQ M).col i,(overQ M).col j] ∧
    ∃ x y : ℚ, x ≠ 0 ∧ y ≠ 0 ∧ (overQ M).col k = x • (overQ M).col i + y • (overQ M).col j

def Reduction : Prop :=
  ∀ {p n : ℕ} (M : Matrix (Fin p) (Fin n) ℤ), M.IsTotallyUnimodular →
    (∀ r (I : Fin r → Fin p) (J : Fin r → Fin n),
      ((overQ M).submatrix I J).det ≠ 0 ↔ ((red M).submatrix I J).det ≠ 0) ∧
    (∀ X, LinearIndepOn ℚ (overQ M).col X ↔ LinearIndepOn (ZMod 2) (red M).col X) ∧
    (∀ i j, LinearIndependent ℚ ![(overQ M).col i,(overQ M).col j] →
      (red M).col i ≠ (red M).col j) ∧
    (∀ i j k, Triple M i j k → ∃ a b : ℤ, IsUnit a ∧ IsUnit b ∧
      M.col k = a • M.col i + b • M.col j)

def Standard : Prop := FullMinors ∧ Fundamental ∧ Incidence ∧ Reduction

end GroupOptimization.GeneralDeltaIP.Astra.Host
