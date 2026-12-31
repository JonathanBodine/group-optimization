import GeneralDeltaIP.TerminalLift.Shores
import GeneralDeltaIP.TerminalDelete.Basic

/-! # Both shores must gain a rank when the cut lifts

The quotient loses one rank overall. Since the lifted boundary must
have rank at least three, equality holds in both one-rank estimates.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Module Binary

namespace Lifting

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S : Set K} {Q H W : Submodule (ZMod 2) K}
    {p : K →ₗ[ZMod 2] K} {e : K}

theorem growth (pv : Pivot S Q H e p) (sub : W ≤ whole S Q) :
    rk W ≤ rk (W.map p) + 1 ∧ (rk W = rk (W.map p) + 1 → e ∈ W) := by
  have ker : W ⊓ LinearMap.ker p ≤ lin {e} := by
    rw [← pv.ker]
    exact inf_le_inf_right _ sub
  have upper : rk (W ⊓ LinearMap.ker p) ≤ rk (lin {e}) := Submodule.finrank_mono ker
  have dim : rk (W.map p) + rk (W ⊓ LinearMap.ker p) = rk W :=
    finrank_map_add_finrank_inf_ker W p
  have le := Deletion.singleton e
  refine ⟨by omega,fun eq ↦ ?_⟩
  have rev : rk (lin {e}) ≤ rk (W ⊓ LinearMap.ker p) := by omega
  have same := Submodule.eq_of_le_of_finrank_le ker rev
  exact (show e ∈ W ⊓ LinearMap.ker p by rw [same]; exact Submodule.mem_span_singleton_self _).1

end Lifting

theorem liftFailure : LiftFailure := by
  intro K _ _ _ S Q H e p U V pv pub str fail
  obtain ⟨X,Y,sub,rest,ey,left,right⟩ := Lifting.shores pv fail
  have total := projectSpan S Q H e p pv
  have rne : whole Y Q ≠ whole S Q := by
    intro eq
    rw [eq,pv.onto] at right
    exact fail.gap (right.symm.trans total.symm)
  have le : lin X ≤ whole S Q := (Submodule.span_mono sub).trans le_sup_right
  have re : whole Y Q ≤ whole S Q :=
    sup_le_sup le_rfl (Submodule.span_mono (show Y ⊆ S by rw [rest]; exact Set.sdiff_subset))
  have em : e ∈ whole Y Q := Near.member ey
  have out := Lifting.outside_image pv re em
  rw [right] at out
  obtain ⟨lx,hit⟩ := Lifting.growth pv le
  have ly := (Lifting.growth pv re).1
  rw [left] at lx hit
  rw [right] at ly
  have cut := Deletion.cut Q sub rest
  have small := Deletion.cut Q fail.sub fail.rest
  rw [total] at small
  have dims := pv.hyper
  have lower : 3 ≤ rk (boundary X Y Q) := by
    rw [rest] at rne ⊢
    exact str X sub rne
  have floor : rk Q ≤ rk (whole V Q) :=
    Submodule.finrank_mono (show Q ≤ whole V Q from le_sup_left)
  have low := fail.low
  have lx' : rk (lin X) = rk (lin U) + 1 := by omega
  have lne : lin X ≠ whole S Q := fun eq ↦ by
    have := congrArg rk eq
    omega
  have rank : rk (boundary X Y Q) = 3 := by omega
  exact ⟨X,Y,boundary X Y Q,⟨sub,rest,rfl,rank,lne,rne⟩,⟨hit lx',em⟩,by omega,lx',out⟩

end GroupOptimization.GeneralDeltaIP.Terminal
