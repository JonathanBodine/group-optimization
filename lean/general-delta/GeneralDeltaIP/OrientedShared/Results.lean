import GeneralDeltaChallenges.OrientedTest
import GeneralDeltaIP.OrientedGap.Results
import GeneralDeltaIP.RolesSides.Results

/-! # Shared cuts and the order across a gap -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Filter Roles
open GroupOptimization.GeneralDeltaIP.Cross

private theorem observedJump {X : Type} {h k : ℕ} {A : Study X h k} {P : Model A}
    (obs : observes A P) {j c : Role A} (s : spatial P j c) :
    ∀ᶠ x in A.G.one, (Roles.extend (A.world x)).jump (j.idx x) (c.idx x) = 1 := by
  filter_upwards [obs.diag j c false, obs.diag j c true] with x base total
  change (Roles.extend (A.world x)).base (j.idx x) (c.idx x) = P.inner.base j c at base
  change (Roles.extend (A.world x)).base (j.idx x) (c.idx x) +
    (Roles.extend (A.world x)).jump (j.idx x) (c.idx x) = P.inner.base j c + P.inner.jump j c at total
  rw [base] at total
  exact (add_left_cancel total).trans s

theorem shared : Oriented.Shared := by
  intro X h k A P obs i j b d pass c s
  obtain ⟨motion,before,_⟩ := passOrder i j b d pass
  apply enclose i j j c b d (face P j b) (!face P j b) before pass.2.1
  filter_upwards [pass.2.2, firstFace obs j b d motion, observedJump obs s] with x g faceEq jump
  have bounds := (atSite _ d _ _ jump).2
  rw [faceEq] at bounds
  exact ⟨g.2.1.2.1, bounds⟩

theorem gapOrderOf (st : SideTest) : GapOrder := by
  intro X h k A P obs loc i j b d pass
  have diag : spatial P j j := ((lines obs).1 j j).mpr (.inl (equivalences.1.refl j))
  have prev : spatial P j (shift j (-1)) := by
    apply ((lines obs).1 _ _).mpr
    right
    rw [shift_add, neg_add_cancel, shift_zero]
    exact equivalences.1.refl j
  obtain ⟨live,start⟩ := braced obs i j b d (shared obs i j b d pass j diag)
  refine ⟨(classify obs loc i j).1.mpr ⟨?_, live⟩, (st obs i j b live).mp ?_⟩
  · exact (braced obs i _ b d (shared obs i j b d pass _ prev)).1
  obtain ⟨x,g,jump,init,read⟩ :=
    (pass.2.2.and ((observedJump obs diag).and (start.and (obs.diag i j (face P i (!b)))))).exists
  have low := (atSite _ d _ _ jump).2.1
  rw [← g.2.1.2.1] at low
  have earlier := lt_trans (g.2.1.2.2 (face P i (!b)) _) low
  exact read.symm.trans (((cutLaw _ d _ _ _).1.mpr earlier).trans init)

end GroupOptimization.GeneralDeltaIP.Oriented
