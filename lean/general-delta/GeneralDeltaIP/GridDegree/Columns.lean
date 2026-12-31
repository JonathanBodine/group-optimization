import GeneralDeltaIP.GridDegree.Edge
import GeneralDeltaIP.GridResponse.Results
import GeneralDeltaIP.GridLoop.Results

/-! # Comparing prefix columns after retaining only the test rows -/

namespace GroupOptimization.GeneralDeltaIP.Grid.Incidence

open Relations Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {w : E → Bits E} {B : Set E}
    {n a k : ℕ}

/-- A column indexed by a pair has its own private row and a nonempty
prefix of the common rows. The two tests recover both indices. -/
theorem columns (col : ColumnDensity) (sparse : Sparse n a) (exc : OmitBoth n U)
    (basis : IsBasis U B) (axes : Axes U B w)
    (x y : Fin k → E) (p : Fin k × Fin k → E)
    (subx : ∀ i, x i ∈ B) (suby : ∀ i, y i ∈ B)
    (common : ∀ i j h, w (x i) (p (j,h)) = 1 ↔ i ≤ h)
    (privateRow : ∀ i j h, w (y i) (p (j,h)) = 1 ↔ i = j) :
    k*k ≤ a * (k+k) := by
  let R := Set.range x ∪ Set.range y
  let A := B \ (B \ R)
  have left (i) : x i ∈ A := ⟨subx i,fun h ↦ h.2 (.inl (Set.mem_range_self i))⟩
  have right (i) : y i ∈ A := ⟨suby i,fun h ↦ h.2 (.inr (Set.mem_range_self i))⟩
  have recover (i j : Fin k × Fin k) (same : ∀ e ∈ A, w e (p i) = w e (p j)) : i = j := by
    rcases i with ⟨d,h⟩
    rcases j with ⟨b,l⟩
    refine Prod.ext ((privateRow d b l).mp ?_) (le_antisymm ?_ ?_)
    · exact (same _ (right d)).symm.trans ((privateRow d d h).mpr rfl)
    · exact (common h b l).mp ((same _ (left h)).symm.trans ((common h d h).mpr le_rfl))
    · exact (common l d h).mp ((same _ (left l)).trans ((common l b l).mpr le_rfl))
  have distinct : Distinct w A (Set.range p) := by
    constructor
    · rintro _ ⟨⟨i,h⟩,rfl⟩
      exact ⟨x h,left h,((common h i h).mpr le_rfl).trans_ne one_ne_zero⟩
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ same
    exact congrArg p (recover i j same)
  have inj : Function.Injective p := fun i j eq ↦ recover i j (fun _ _ ↦ by rw [eq])
  have retain := axes.retained basis (show B \ R ⊆ B from Set.sdiff_subset)
  have bound := col n a sparse _ A _ w (paddedExclusion n U (B \ R) exc).1
    retain.1 retain.2 distinct
  have card : A.ncard ≤ k+k := by
    have sub : A ⊆ R := fun _ h ↦ by_contra fun miss ↦ h.2 ⟨h.1,miss⟩
    have small := (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (range_bound x) (range_bound y)))
    rwa [Nat.card_fin] at small
  rw [Set.ncard_range_of_injective inj,Nat.card_prod,Nat.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_left _ card)

end GroupOptimization.GeneralDeltaIP.Grid.Incidence
