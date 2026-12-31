import GeneralDeltaChallenges.SquareTestRank
import GeneralDeltaIP.RepairTable.Results
import GeneralDeltaIP.FlagLipschitz.Results

/-! # Transferring flag and row bounds through rank edits -/

namespace GroupOptimization.GeneralDeltaIP.SquareTest

open Binary Relations PairRepair Module

theorem editFlags : EditFlags := by
  rintro X E _ f g k r ⟨U,hf,small⟩ ⟨V,hg⟩ ⟨W,rank,diff⟩
  have left : U ≤ V ⊔ W := by
    intro y hy
    obtain ⟨x,rfl⟩ := (hf y).mp hy
    exact Submodule.mem_sup.mpr ⟨_, (hg _).mpr ⟨x,rfl⟩, _, diff x, by abel⟩
  have right : V ≤ U ⊔ W := by
    intro y hy
    obtain ⟨x,rfl⟩ := (hg y).mp hy
    exact Submodule.mem_sup.mpr ⟨_, (hf _).mpr ⟨x,rfl⟩, _, W.neg_mem (diff x), by abel⟩
  refine ⟨V,hg,(Flag.lipschitz V U).trans (Nat.add_le_add small ?_)⟩
  have bound (A B : Space E) (le : A ≤ B ⊔ W) : deficit A B ≤ r := by
    rw [deficit, inf_comm]
    have := sup_cost le
    omega
  rw [two_mul]
  exact Nat.add_le_add (bound V U right) (bound U V left)

theorem editCost : EditCost := by
  rintro I J K _ _ _ P Q a k r diff ⟨V,rank,small⟩
  let W := (rows (P-Q) Set.univ).map a
  have dim : finrank (ZMod 2) W ≤ r := (Submodule.finrank_map_le _ _).trans diff
  refine ⟨V ⊔ W, ?_, ?_⟩
  · have := Submodule.finrank_sup_add_finrank_inf_eq V W
    omega
  intro j hj
  obtain ⟨e,mem,wt⟩ := small j hj
  have err : a (P j - Q j) ∈ W :=
    ⟨(P-Q) j, Submodule.subset_span ⟨j,hj,rfl⟩, rfl⟩
  refine ⟨e + a (P j - Q j), Submodule.mem_sup.mpr ⟨_,mem,_,err,rfl⟩, ?_⟩
  rw [Function.comp_apply, map_sub, show a (P j) - (e + (a (P j) - a (Q j))) =
    a (Q j) - e by abel]
  exact wt

end GroupOptimization.GeneralDeltaIP.SquareTest
