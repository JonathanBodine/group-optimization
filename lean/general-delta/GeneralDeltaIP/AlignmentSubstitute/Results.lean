import GeneralDeltaChallenges.AlignmentLocal

namespace GroupOptimization.GeneralDeltaIP.Alignment

theorem reverseLine : ReverseLine := by
  intro R C S T A p q path a b
  change A.jump (p (b+1)) (q a) = 1 ↔ _
  rw [path]
  omega

theorem substitute : Substitute := by
  intro R C S T A p q path bound r i hit
  have near := bound q _ (reverseLine A p q path) r
  have exactAt (j : ℤ) : A.jump r (q j) = 1 ↔ i = j ∨ i = j+1 := by
    constructor
    · intro contact
      have left := abs_le.mp (near j (i-1) contact hit.1)
      have right := abs_le.mp (near j i contact hit.2)
      omega
    · rintro (eq | eq)
      · rw [← eq]
        exact hit.2
      · rw [show j = i-1 by omega]
        exact hit.1
  constructor
  · intro a b
    by_cases eq : a = i
    · subst a
      simpa [replace] using exactAt b
    · simpa [replace, eq] using path a b
  · intro j both
    have left := (exactAt (j-1)).mp both.1
    have right := (exactAt j).mp both.2
    omega

end GroupOptimization.GeneralDeltaIP.Alignment
