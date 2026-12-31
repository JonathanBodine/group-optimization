import GeneralDeltaChallenges.TreeLaws
import GeneralDeltaIP.ParallelJoin.Results

/-! # Interpreting the encoded factors as equation families -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

open DisplayTree Terminals Binary

theorem treeReads : TreeReads := by
  intro E P rep zero
  have leafRep : Gain.Represents (leaf E) P := by
    rintro n L z (⟨rfl,_⟩|⟨y,ok,_⟩)
    · exact zero L
    exact rep _ _ y ok
  intro h
  induction h with
  | zero => exact leafRep
  | succ h ih =>
    rintro n L z (l|⟨X,V,Y,u,v,rfl,left,right,_⟩)
    · exact Or.inl (leafRep n L z l)
    exact Or.inr (parallelJoin _ _ X V Y (ih _ _ _ left) (ih _ _ _ right))

theorem orientation {q : ℕ} {P : Gain.Family}
    (rep : ∀ {n : ℕ} (F : Terminals.Frame n), F.Valid q → P n (dual F.space)) :
    Gain.Represents (reported q) (either (WingFamily q) P) := by
  rintro n X _ ⟨b,F,z,ok,eq,aux,_⟩
  have rev : Shore.polar b F.space = X := by rw [← eq]; cases b <;> simp [Shore.polar]
  rw [← rev]
  cases b
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,wing,_⟩ := aux
    exact Or.inl wing
  exact Or.inr (rep F ok)

end GroupOptimization.GeneralDeltaIP.Terrain
