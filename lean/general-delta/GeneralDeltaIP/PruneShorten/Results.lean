import GeneralDeltaChallenges.PruneActive
import GeneralDeltaIP.Triangular.Active

/-! # Appending an active pair to a list lifted from a projection -/

namespace GroupOptimization.GeneralDeltaIP

open Matrix Binary Function Relations Triangular
open scoped Classical

theorem Triangular.Active.append {E : Type} [Fintype E] {r k : ℕ} {A : Matrix (Fin r) E ℤ}
    {x : Bits E} {t : Bits (Fin r)} (active : Active A x t)
    {X : Fin k → Bits E} {T : Fin k → Bits (Fin r)} (list : IsList A X T)
    (dis : ∀ i, Apart (X i) (cocycle A t)) (zero : ∀ i, pairing A (X i) t = 0) :
    IsList A (Fin.snoc X x) (Fin.snoc T t) := by
  constructor
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using active.cycle
    | cast i => simpa only [Fin.snoc_castSucc] using list.cycle i
  · intro i j le
    cases i using Fin.lastCases with
    | last =>
      rw [le_antisymm (Fin.le_last j) le,Fin.snoc_last,Fin.snoc_last]
      exact active.apart
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using dis i
      | cast j => simpa only [Fin.snoc_castSucc] using list.apart i j le
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using active.nonzero
    | cast i => simpa only [Fin.snoc_castSucc] using list.diagonal i
  · intro i j lt
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) lt).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using zero i
      | cast j => simpa only [Fin.snoc_castSucc] using list.upper i j lt

theorem Prune.shorten : Prune.Shorten := by
  intro E _ r U A lift x t hx apart nz S off kill
  have active : Active A x t := ⟨by rwa [lift.2],apart,nz⟩
  have h : Restriction A ∅ (Subtype.val : S → E) (project U S) := lift.restriction_copies _
  obtain ⟨k,X,T,bound,list,supp,_⟩ := h.lift_list h.vanishing_zero
  have inside (i) : support (X i) ⊆ S := by
    intro e he
    by_contra out
    apply he (supp i e (Set.notMem_empty _) ?_)
    rintro ⟨j,rfl⟩
    exact out j.property
  have dis (i) : Apart (X i) (cocycle A t) := fun _ he ↦ off (inside i he)
  have zero (i) : pairing A (X i) t = 0 :=
    kill _ (by rw [← lift.2]; exact list.cycle i) (inside i)
  exact lt_of_le_of_lt bound (active.append list dis zero).le_maxLength

end GroupOptimization.GeneralDeltaIP
