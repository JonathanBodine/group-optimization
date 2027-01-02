module

public import TrimodularChallenges.Mass

/-!
# Marked circuits and neighborhood colorings · §8.2–8.3

In each TU kernel, κ indexes the marks and X assigns their positions.
The map X need not be injective. A price is nonnegative on the
nonnegative part of the kernel. An edge uses an exact pair of marks.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP

open Circuits Finset
open scoped Classical

def hitMarks {ι κ : Type} [Fintype κ] (X : κ → ι) (q : ι → ℤ) : Finset κ :=
  univ.filter fun i ↦ q (X i) ≠ 0

def markEdge {ι κ ρ : Type} [Fintype ι] [Fintype κ]
    (T : Matrix ρ ι ℤ) (X : κ → ι) (P : (ι → ℤ) → Prop) (i j : κ) : Prop :=
  i ≠ j ∧ ∃ q, Circuit (null T) q ∧ 0 ≤ q ∧ hitMarks X q = {i,j} ∧ P q

/-- Lemma 8.4. The modular test uses the sum of the marked readings,
including multiplicity. Every color must occur on each cheap p-mark circuit. -/
def MarkedColors : Prop :=
  ∀ {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
    (T : Matrix ρ ι ℤ) (X : κ → ι) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (p : ℕ),
    T.IsTotallyUnimodular → (p = 2 ∨ p = 3) →
    (∀ q, Circuit (null T) q → |∑ i, q (X i)| ≤ 3) →
    (∀ x ∈ null T, 0 ≤ x → 0 ≤ c x) →
    (∀ q, Circuit (null T) q → 0 ≤ q → ¬ (p : ℤ) ∣ ∑ i, q (X i) → 1 ≤ c (realVec q)) →
    ∃ color : κ → Fin p, ∀ q, Circuit (null T) q → 0 ≤ q →
      (∑ i, q (X i)) = p → c (realVec q) < 1 / 10^7 →
      ∀ j, ∃ i ∈ hitMarks X q, color i = j

/-- Lemma 8.5. Edges here carry no price restriction. -/
def NoNeighborTriple : Prop :=
  ∀ {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ] (T : Matrix ρ ι ℤ) (X : κ → ι),
    T.IsTotallyUnimodular → (∀ q, Circuit (null T) q → |∑ i, q (X i)| ≤ 3) →
    (∀ q, Circuit (null T) q → 0 ≤ q → (hitMarks X q).card ≠ 1) →
    ∀ q, Circuit (null T) q → 0 ≤ q → (hitMarks X q).card = 3 →
      ∀ i, ¬ ∀ j ∈ hitMarks X q, markEdge T X (fun _ ↦ True) i j

/-- Corollary 8.6. The coloring is local to each open neighborhood. -/
def CheapPairNeighborhoods : Prop :=
  ∀ {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
    (T : Matrix ρ ι ℤ) (X : κ → ι) (π : (ι → ℝ) →ₗ[ℝ] ℝ),
    T.IsTotallyUnimodular → (∀ q, Circuit (null T) q → |∑ i, q (X i)| ≤ 3) →
    (∀ x ∈ null T, 0 ≤ x → 0 ≤ π x) →
    (∀ q, Circuit (null T) q → 0 ≤ q → (hitMarks X q).card = 1 → 10^30 ≤ π (realVec q)) →
    let edge := markEdge T X (fun q ↦ π (realVec q) < 10^17)
    ∀ v, ∃ color : κ → Bool, ∀ i j, edge v i → edge v j → edge i j → color i ≠ color j

/-- Lemma 8.7 with an explicit absolute constant. -/
def LargeIndependentSet : Prop :=
  ∀ {ι : Type} [Fintype ι] (G : SimpleGraph ι),
    (∀ v, ∃ c : ι → Bool, ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y → c x ≠ c y) →
    ∃ S : Finset ι, G.IsIndepSet (S : Set ι) ∧ (Nonempty ι → S.Nonempty) ∧
      Real.sqrt ((Fintype.card ι : ℝ) * Real.log (2 * Fintype.card ι)) ≤ 16 * S.card

/-- Lemma 8.8. The finite type τ indexes the entries before deduplication.
Take J to be precisely the image of the selected sublist. -/
def MarkSelection : Prop :=
  ∀ {ι κ ρ τ : Type} [Fintype ι] [Fintype κ] [Fintype ρ] [Fintype τ] [Nonempty τ]
    (T : Matrix ρ ι ℤ) (X : κ → ι) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (f : τ → κ),
    T.IsTotallyUnimodular → (∀ q, Circuit (null T) q → |∑ i, q (X i)| ≤ 3) →
    (∀ x ∈ null T, 0 ≤ x → 0 ≤ c x) →
    (∀ q, Circuit (null T) q → 0 ≤ q → (hitMarks X q).card = 1 → 1 < c (realVec q)) →
    ∃ (A : Finset τ) (J : Finset κ), A.Nonempty ∧ J = A.image f ∧
      Real.sqrt ((Fintype.card τ : ℝ) * Real.log (2 * Fintype.card τ)) ≤ 48 * A.card ∧
      (∀ q, Circuit (null T) q → 0 ≤ q → (hitMarks X q : Set κ) ⊆ J →
        (hitMarks X q).card = 2 → 1 / 10^13 ≤ c (realVec q)) ∧
      (∀ q, Circuit (null T) q → 0 ≤ q → (hitMarks X q : Set κ) ⊆ J →
        (hitMarks X q).Nonempty → 1 / 10^20 ≤ c (realVec q))

end GroupOptimization.TrimodularIP
