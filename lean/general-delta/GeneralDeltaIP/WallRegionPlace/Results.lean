import GeneralDeltaChallenges.WallRegionPlace
import GeneralDeltaIP.TrackWall.Results
import GeneralDeltaIP.BrickUnique.Results

/-! # Even translations preserve and reflect the wall steps -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall

private theorem links_iff {r s x y : ℕ} {p : Site s → Site r} (parity : (x+y)%2 = 0)
    (column : ∀ u, col (p u) = x + col u) (level : ∀ u, row (p u) = y + row u)
    (u v : Site s) :
    (∃ i, lo s i = u ∧ hi s i = v) ↔ (∃ e, lo r e = p u ∧ hi r e = p v) := by
  rw [wallSteps,wallSteps,column,column,level,level]
  omega

theorem place : Place := by
  intro r s x y left bottom right top parity
  have inside (u : Site s) : Point r (x + col u) (y + row u) := by
    have h := (wallPoints s).1 u
    unfold Point at h ⊢
    omega
  choose p column level using fun u ↦ (wallPoints r).2.1 _ _ (inside u)
  have inj : Function.Injective p := by
    intro u v eq
    apply (wallPoints s).2.2
    · exact Nat.add_left_cancel ((column u).symm.trans ((congrArg col eq).trans (column v)))
    exact Nat.add_left_cancel ((level u).symm.trans ((congrArg row eq).trans (level v)))
  choose l low high using fun i : Link s ↦
    (links_iff parity column level (lo s i) (hi s i)).mp ⟨i,rfl,rfl⟩
  refine ⟨p,l,parity,inj,?_,column,level,low,high⟩
  intro i j eq
  exact Brick.unique s i j
    (inj ((low i).symm.trans ((congrArg (lo r) eq).trans (low j))))
    (inj ((high i).symm.trans ((congrArg (hi r) eq).trans (high j))))

theorem fill : Fill := by
  intro r s x y p l h
  constructor
  · intro P left right bottom top
    have inside : Point s (col P - x) (row P - y) := by
      unfold Point
      omega
    obtain ⟨u,hx,hy⟩ := (wallPoints s).2.1 _ _ inside
    refine ⟨u,(wallPoints r).2.2 _ _ ?_ ?_⟩
    · rw [h.column,hx]
      omega
    rw [h.level,hy]
    omega
  rintro e ⟨u,low⟩ ⟨v,high⟩
  obtain ⟨i,hu,hv⟩ := (links_iff h.parity h.column h.level u v).mpr ⟨e,low.symm,high.symm⟩
  exact ⟨i,Brick.unique r _ _ (by rw [h.left,hu,low]) (by rw [h.right,hv,high])⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
