import GeneralDeltaIP.ClassStep.Step

/-! # Iterating the class lifting step from the zero gain space -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

theorem ClassLift.mono {P : Family} {a b d : ℕ} (lift : ClassLift P b d)
    (le : a ≤ b) : ClassLift P a d := by
  obtain ⟨ε, L, he, hl, solve⟩ := lift
  exact ⟨ε, L, he, hl, fun T W hr ↦ solve T W (hr.trans le)⟩

theorem ClassSplitting.mono {P : Family} {a b d : ℕ} (split : ClassSplitting P b d)
    (le : a ≤ b) : ClassSplitting P a d := by
  obtain ⟨B, hb, solve⟩ := split
  exact ⟨B, hb, fun T W hr ↦ solve T W (hr.trans le)⟩

theorem classInduction : ClassInduction := by
  intro P Q a d hd closed
  induction a with
  | zero =>
    intro _ _ _
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro N h r T W hr _ _ _ _ _ _ _
    have eq : r = 0 := by omega
    subst r
    exact ⟨0, fun _ ↦ Or.inl rfl, mulVec_zero _, funext fun i ↦ i.elim0⟩
  | succ a ih =>
    intro split other choices
    obtain ⟨C, hc, step⟩ := choices a (Nat.lt_succ_self a)
    have lower := ih (split.mono (Nat.le_succ a)) (other.mono (Nat.le_succ a))
      (fun r hr ↦ choices r (Nat.lt_succ_of_lt hr))
    exact classStep P Q a d C hd hc closed split lower other step

end GroupOptimization.GeneralDeltaIP.Gain
