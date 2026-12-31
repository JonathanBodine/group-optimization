import GeneralDeltaChallenges.AlignmentLocal

/-! # A column of one line cannot meet a second line at just one row -/

namespace GroupOptimization.GeneralDeltaIP.Alignment

theorem noSingletonOf (substRow : Substitute) : NoSingleton := by
  intro R C S T A loc p q u v base other b i lone
  have left := loc.test p q base (v b) i lone (u b) ((other b b).2 (.inl rfl))
  have right := loc.test p q base (v b) i lone (u (b+1)) ((other _ b).2 (.inr rfl))
  have l := (substRow A p q base loc.across (u b) i left).1
  obtain ⟨r, unique⟩ := substRow A p q base loc.across (u (b+1)) i right
  have hit := (other (b+1) (b+1)).2 (.inl rfl)
  -- Without a second contact, the two rows two steps apart would cover the same site.
  have extra : ∃ j, j ≠ i ∧ A.jump (p j) (v (b+1)) = 1 := by
    by_contra! none
    have one : alone A (replace p i (u (b+1))) (v (b+1)) i := by
      intro j
      by_cases eq : j = i
      · simp [replace, eq, hit]
      · simp [replace, eq, none j eq]
    have far := loc.test _ _ r _ _ one (u (b+1+1)) ((other _ (b+1)).2 (.inr rfl))
    have gap := loc.bound u v other (q i) b (b+1+1) left.2 far.2
    rw [abs_le] at gap
    omega
  obtain ⟨j, ne, hj⟩ := extra
  -- Replacing by the left row removes the contact at i, leaving j alone.
  have single : alone A (replace p i (u b)) (v (b+1)) j := by
    intro k
    by_cases eq : k = i
    · have miss : A.jump (u b) (v (b+1)) ≠ 1 := by
        intro e
        have := (other b (b+1)).1 e
        omega
      simp [replace, eq, miss, Ne.symm ne]
    simp only [replace, ite_eq_right eq]
    constructor
    · intro hk
      have test (t : ℤ) (ht : t ≠ i) (h : A.jump (p t) (v (b+1)) = 1) :
          A.jump (replace p i (u (b+1)) t) (v (b+1)) = 1 := by
        simpa [replace, ht] using h
      have center : A.jump (replace p i (u (b+1)) i) (v (b+1)) = 1 := by
        simpa [replace] using hit
      have dist := loc.bound _ _ r (v (b+1))
      have a := abs_le.mp (dist i j center (test j ne hj))
      have c := abs_le.mp (dist i k center (test k eq hk))
      have d := abs_le.mp (dist j k (test j ne hj) (test k eq hk))
      omega
    · rintro rfl
      exact hj
  exact ne (unique j (loc.test _ _ l _ _ single (u (b+1)) hit))

end GroupOptimization.GeneralDeltaIP.Alignment
