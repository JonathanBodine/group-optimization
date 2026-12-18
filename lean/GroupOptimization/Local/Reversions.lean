module

public import GroupOptimization.Local.LabelTest

/-!
# Products of label differences

For a zero-sum-free sequence, the product of the differences 1 − e_g
has constant coefficient one. After translation by any label outside the
negatives of the subset sums that coefficient is zero. Induction on the
sequence proves both claims without enumerating a powerset.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Prime

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G]
variable {p d N : ℕ} {I : Finset ι} {δ : ι → G} {D : Finset (Finset V)} {H : Filtration p G N}

/-- No nonempty subsequence of label reversions preserves the target. -/
def ZeroFree (I : Finset ι) (δ : ι → G) : Prop :=
  ∀ B ⊆ I, B.Nonempty → (∑ j ∈ B, δ j) ≠ 0

variable [Fact p.Prime]

end GroupOptimization.Positive.Local.Prime
