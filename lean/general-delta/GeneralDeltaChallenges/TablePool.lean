import GeneralDeltaChallenges.TablePieces
import GeneralDeltaChallenges.TableDemands
import GeneralDeltaChallenges.BlockGood

/-! # A near partition separating designated mark groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

variable {s : I → Set E}

/-- Each group can be the sole left group. The ungrouped marks in R
are always on the right. P contains the free physical columns. -/
structure Family (U : Space E) (P S T R : Set E) (m : ℕ) (s : I → Set E) : Prop where
  spans : Spans U P
  lo : Lower U P S T m
  left : Disjoint S (T ∪ R)
  free : Disjoint P (S ∪ T ∪ R ∪ ⋃ i, s i)
  rest : Disjoint (⋃ i, s i) (S ∪ T ∪ R)
  apart : ∀ i j, i ≠ j → Disjoint (s i) (s j)
  zero : Accept U P S T m ∅ (R ∪ ⋃ i, s i)
  single : ∀ i, Accept U P S T m (s i) (R ∪ ⋃ j, ⋃ (_ : j ≠ i), s j)

def pool (P S T R : Set E) (s : I → Set E) := P ∪ (S ∪ T ∪ R ∪ ⋃ i, s i)

def Available : Prop :=
  ∀ {E I : Type} [Fintype E] (U : Space E) (P S T R : Set E) (m : ℕ) (s : I → Set E),
    Family U P S T R m s → Bands (keep U (pool P S T R s)) S (T ∪ R) m s

def Separated (U : Space E) (R : Set E) (s : I → Set E) :=
  ∃ t : E → Option I,
    (∀ i, ∀ e ∈ s i, t e = some i) ∧ (∀ e ∈ R, t e = none) ∧
    ∀ i, ∀ x ∈ U, (t ⁻¹' {i}).indicator x ∈ U

def GroupTags : Prop :=
  ∀ {E I : Type} [Fintype I] (U : Space E) (R : Set E) (s J : I → Set E),
    (∀ i, s i ⊆ J i) → (∀ i, Disjoint (J i) R) →
    (∀ i j, i ≠ j → Disjoint (J i) (J j)) →
    (∀ i, ∀ x ∈ U, (J i).indicator x ∈ U) → Separated U R s

def Split : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (U : Space E)
    (P S T R : Set E) (m : ℕ) (s : I → Set E),
    Family U P S T R m s →
      ∃ W, distance (keep U (pool P S T R s)) W ≤ 2*m ∧ Separated W R s

end GroupOptimization.GeneralDeltaIP.TableCut
