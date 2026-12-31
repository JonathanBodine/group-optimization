import GeneralDeltaIP.TerminalLift.Results
import GeneralDeltaIP.TerminalClose.Results
import GeneralDeltaIP.TerminalCollapse.Results
import GeneralDeltaIP.TerminalFour.Results

/-! # The only possible failures after a pivot

Each failed cut lifts to four spokes. The pivot belongs to their
span, hence identifies two spokes. The projected cut has exactly
three outside points and witnesses a two-sum before projection.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Module

theorem Public.lower {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {M : Type} [Fintype M] {Q : Submodule (ZMod 2) K} {t : K →ₗ[ZMod 2] Bits M}
    (pub : Public Q t) : 3 ≤ rk Q := by
  have large := pub.large
  have : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have size := finrank_even M
  have le := Submodule.finrank_map_le t Q
  rw [pub.full] at le
  unfold rk
  omega

theorem pivotWeak : PivotWeak := by
  intro K _ _ _ M _ S Q H e p t pub tr strong short pv
  have failure (U V) (fail : Fails (drop S e p) Q U V) :
      ProperTriple (drop S e p) Q U V ∧ TwoSum S H := by
    obtain ⟨X,Y,B,cut,hit,low,growth,image⟩ := liftFailure S Q H e p U V pv pub.lower strong fail
    have rank := short X Y B cut
    have spokes := smallCut S X Y Q B t pub tr strong cut rank
    have sub : outside S (whole Y Q) ⊆ X := by
      intro a ha
      by_contra out
      apply ha.2
      apply Near.member
      rw [cut.rest]
      exact ⟨ha.1,out⟩
    have eq : lin (outside S (whole Y Q)) = lin X :=
      Submodule.eq_of_le_of_finrank_le (Submodule.span_mono sub) (rank.trans spokes.rank.symm).le
    rw [cut.meet] at hit
    obtain ⟨count,pair⟩ := collapseSpokes S Q H e p _ pv spokes hit.2 (eq.symm ▸ hit.1)
    rw [image] at count
    exact ⟨⟨low,by omega,count⟩,pair⟩
  refine ⟨fun U V bad ↦ (failure U V bad).1,?_⟩
  intro no U sub gap
  by_contra! low
  exact no (failure U _ ⟨sub,rfl,gap,Nat.le_of_lt_succ low⟩).2

end GroupOptimization.GeneralDeltaIP.Terminal
