import GeneralDeltaIP.LocalStep.Results
import GeneralDeltaIP.InteriorStep.Results
import GeneralDeltaIP.FirstLift.Results
import GeneralDeltaIP.WordExchange.Results
import GeneralDeltaIP.Supplied.Results

/-! # Simultaneous induction on the gain rank, at all determinant bounds

The scalar case uses TU optimization and bounded circuit increments.
Neither geometric input is needed before rank two. To pass to the
next rank we first prove splitting, then use that splitting for lifting.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

theorem roundCap_pos (a : ℕ) {d : ℕ} (hd : 0 < d) : 0 < roundCap a d :=
  Nat.mul_pos hd (pow_pos (Nat.factorial_pos d) a)

theorem lifting_by_rank (thin : ThinSupports) (dense : InteriorRecovery) (a : ℕ) :
    ∀ d, 0 < d → TUSplitting a d ∧ SmallLift a d := by
  induction a with
  | zero =>
    intro d hd
    obtain ⟨B,hB,split⟩ := singleSplitting d hd
    exact ⟨⟨B,hB,fun T W hr ↦ split T W (hr.trans (by decide))⟩,smallLift_zero d⟩
  | succ a ih =>
    intro d hd
    rcases Nat.eq_zero_or_pos a with rfl|ha
    · exact ⟨singleSplitting d hd,firstLift d hd⟩
    have lower := (ih _ (roundCap_pos a hd)).2
    have localRound := localStep a d lower (thin a d ha hd)
    have split := unionReduction (a+1) d localRound
    exact ⟨split,interiorStep a d lower split (dense (a+1) d (by omega) hd split)⟩

theorem liftInduction : LiftInduction := fun thin dense ↦
  ⟨fun a d hd ↦ (lifting_by_rank thin dense a d hd).1,
    fun a d hd ↦ (lifting_by_rank thin dense a d hd).2⟩

/-- At rank two the lower-rank theorem is already available. -/
theorem two_splitting {d : ℕ} (hd : 0 < d) (thin : ThinUnions 1 d) :
    TUSplitting 2 d :=
  unionReduction 2 d (localStep 1 d (firstLift _ (roundCap_pos 1 hd)) thin)

end GroupOptimization.GeneralDeltaIP.Gain
