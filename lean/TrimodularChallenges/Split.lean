module

public import TrimodularChallenges.Main
public import GroupOptimization.Circuits.Rational

/-! # Lemma 2.2 · Domination rounding and exact splitting -/

@[expose] public section
noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits IP Polyhedra GroupConstrainedIP GroupSFM.Machine

def EqualMarkSums {ι : Type} (V : Submodule ℝ (ι → ℝ)) (S : Finset ι)
    (p : ℕ) (C : Fin p → Finset ι) : Prop :=
  (∀ j, C j ⊆ S) ∧ (∀ j k, j ≠ k → Disjoint (C j) (C k)) ∧
    (∀ i ∈ S, ∃ j, i ∈ C j) ∧
    ∀ j, ∀ x ∈ V, ∑ i ∈ C j, x i = (∑ i ∈ S, x i) / (p : ℝ)

def DivisibleMarks {ι : Type} (V : Submodule ℝ (ι → ℝ)) (S : Finset ι) (p : ℕ) : Prop :=
  ∀ z : ι → ℤ, realVec z ∈ V → ∃ k : ℤ, (∑ i ∈ S, realVec z i) / (p : ℝ) = k

/-- The dominance inequality holds on the cone, the split identities on
all of the kernel. In the program input p is the length of an array
of ones. Each piece of the output is represented by its bit mask. -/
def MarkRoundingAndSplit : Prop :=
  (∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] (T : Matrix ρ ι ℤ) (S : Finset ι),
    T.IsTotallyUnimodular →
    (∀ a : ι → ℝ, (∀ z : ι → ℤ, realVec z ∈ null T → ∃ k : ℤ, a ⬝ᵥ realVec z = k) →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (∀ x ∈ null T, 0 ≤ x → t * ∑ i ∈ S, x i ≤ a ⬝ᵥ x) →
      ∃ U ⊆ S, t * S.card ≤ (U.card : ℝ) ∧
        ∀ x ∈ null T, 0 ≤ x → ∑ i ∈ U, x i ≤ a ⬝ᵥ x) ∧
    ∀ p : ℕ, p = 2 ∨ p = 3 → DivisibleMarks (null T) S p →
      ∃ C, EqualMarkSums (null T) S p C) ∧
  ∃ (program : ICode) (d e : ℕ), ∀ {m n : ℕ} (T : Mat ℤ m n) (S : Finset (Fin n)) (p : ℕ),
    T.IsTotallyUnimodular → (p = 2 ∨ p = 3) → DivisibleMarks (null T) S p →
    let count : Fractions p := ⟨1,1,fun _ ↦ zero_lt_one⟩
    Runs program d e (m+n) (.pair (.integerMatrix T) (.pair (.mask S) (.fractions count)))
      (fun out ↦ ∃ C : Fin p → Finset (Fin n),
        out = .vec p (fun j ↦ .mask (C j)) ∧ EqualMarkSums (null T) S p C)

end GroupOptimization.TrimodularIP
