import GeneralDeltaChallenges.TerminalDelete

/-! # Rank bookkeeping for restoring a deleted column -/

namespace GroupOptimization.GeneralDeltaIP.Terminal.Deletion

open Module

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K] [Fintype K]
    {S X Y : Set K} {Q : Submodule (ZMod 2) K}

omit [Fintype K] in
theorem singleton (x : K) : rk (lin {x}) ≤ 1 := by
  unfold rk lin
  by_cases zero : x = 0
  · rw [Submodule.span_singleton_eq_bot.mpr zero,finrank_bot]
    exact Nat.zero_le _
  exact (finrank_span_singleton zero).le

theorem join_one (x : K) (V : Submodule (ZMod 2) K) :
    rk (lin {x} ⊔ V) ≤ rk V + 1 := by
  have le := singleton x
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (lin {x}) V
  unfold rk at *
  omega

theorem left (x : K) (X : Set K) : rk (lin (insert x X)) ≤ rk (lin X) + 1 := by
  rw [← Set.singleton_union,lin,Submodule.span_union]
  exact join_one x _

theorem right (x : K) (Y : Set K) (Q : Submodule (ZMod 2) K) :
    rk (whole (insert x Y) Q) ≤ rk (whole Y Q) + 1 := by
  rw [← Set.singleton_union,whole,lin,Submodule.span_union,sup_left_comm]
  exact join_one x _

theorem cut (Q : Submodule (ZMod 2) K) (sub : X ⊆ S) (rest : Y = S \ X) :
    rk (whole S Q) + rk (boundary X Y Q) = rk (lin X) + rk (whole Y Q) := by
  have eq : lin X ⊔ whole Y Q = whole S Q := by
    rw [whole,sup_left_comm,lin,lin,← Submodule.span_union,rest,Set.union_sdiff_cancel sub]
    rfl
  rw [← eq]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

theorem restore (str : Strong S Q) (sub : X ⊆ S) (rest : Y = S \ X)
    (small : rk (lin X) + rk (whole Y Q) ≤ rk (whole S Q) + 3)
    (proper : rk (lin X) < rk (whole S Q)) (gap : whole Y Q ≠ whole S Q) :
    ∃ U V B, Split S U V Q B := by
  refine ⟨X,Y,boundary X Y Q,sub,rest,rfl,?_,fun eq ↦ proper.ne (congrArg rk eq),gap⟩
  have upper := cut Q sub rest
  subst Y
  have lower : 3 ≤ rk (boundary X (S \ X) Q) := str X sub gap
  change rk (boundary X (S \ X) Q) = 3
  omega

end GroupOptimization.GeneralDeltaIP.Terminal.Deletion
