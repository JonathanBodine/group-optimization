import GeneralDeltaChallenges.OrientedGap
import GeneralDeltaIP.OrientedDirection.Results
import GeneralDeltaIP.RolesOrder.Results

/-! # Consecutive moving sites inherit the direction of a run -/

namespace GroupOptimization.GeneralDeltaIP.Oriented

open Filter Sample Roles

theorem passageOf (succGap : Next) (uniqueGap : Unique) : Passage := by
  intro X h k A i b d motion
  have interior : ∀ᶠ x in A.G.one, inside (A.world x) (i.idx x) :=
    (i.room 0).mono fun _ e ↦ ⟨e.1.le, by omega⟩
  have next : ∀ᶠ z : X × X in view A.G b,
      later (A.world z.1) d (i.idx z.1) (i.idx z.2) := by
    filter_upwards [matchTracks i b, bothView A.G b interior, motion] with z match' bound lt
    exact ⟨match'.1.symm ▸ bound.2, match'.2.1, lt⟩
  let f := fun x ↦ nextSite (A.world x) d (i.idx x)
  have good : ∀ᶠ x in A.G.one, gap (A.world x) d (i.idx x) (f x) := by
    apply (marginal A.G b).1.mpr
    filter_upwards [next, bothView A.G b interior] with z after bound
    exact succGap _ _ _ bound.1 ⟨_, after⟩
  have move : moves A.G f := by
    filter_upwards [both A.G good, A.common, i.move] with z gaps eq ne
    intro same
    obtain ⟨g₁, g₂⟩ := gaps
    rw [eq, same] at g₁
    exact ne (uniqueGap _ _ _ _ _ g₁ g₂)
  obtain ⟨j, eq⟩ := moving A f move (good.mono fun _ g ↦ g.2.1.1)
  refine ⟨j, eq, motion, ?_, by rw [eq]; exact good⟩
  have sep : ∀ᶠ z : X × X in view A.G b, 0 < |i.idx z.2 - f z.1| := by
    obtain ⟨a, c⟩ := separation A.G i.idx f i.move 0
    cases b
    · exact c
    · exact a
  unfold across
  rw [eq]
  filter_upwards [next, bothView A.G b good, sep] with z later' gaps far
  exact (gaps.1.2.2 _ later').resolve_left (fun same ↦ by simp [same] at far)

theorem passOrder : PassOrder := by
  rintro X h k A i j b d ⟨motion, cross, gaps⟩
  have right : ∀ᶠ z : X × X in view A.G b,
      left (A.world z.1) d (i.idx z.2) (j.idx z.2) := by
    filter_upwards [matchTracks i b, bothView A.G b gaps] with z eq g
    rw [eq.1]
    exact g.2.2.1.2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [cross, right] with z lt le
    exact fun x y ↦ lt_trans (lt x false) (le false y)
  · filter_upwards [motion, right] with z lt le
    exact fun x y ↦ lt_trans (lt x false) (le false y)
  · intro same
    obtain ⟨x, g, e⟩ := (gaps.and same).exists
    have lt := g.2.1.2.2 false false
    rw [e] at lt
    exact lt_irrefl _ lt

end GroupOptimization.GeneralDeltaIP.Oriented
