import GeneralDeltaIP.KeepGain.Errors
import GeneralDeltaIP.KeepGain.Perturb
import GeneralDeltaIP.SmallDiagonal.Results

/-! # The gain rank bounds the number of incompatible cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

theorem keepGain : KeepGain := by
  intro a b δ H pos small large
  have hH : 0 ≤ H := zero_le_one.trans large
  obtain ⟨t,low⟩ := smallDiagonal a δ (1 + (b : ℝ)*H) pos (by positivity)
  refine ⟨t,?_⟩
  intro N h r T W F S A rank overlap fix z supp box ker
  by_contra fail
  choose f e err bound strict using fun i ↦
    forceOne T W pos small large (fix i) supp box ker (fun v ↦ fail ⟨i,v⟩)
  have rows (i) : ∑ j, |f i (realMatrix W *ᵥ e j)| ≤ 1 + (b : ℝ)*H :=
    smallError T F A H hH overlap e err ((f i).comp (realMatrix W).mulVecLin) (bound i)
  obtain ⟨i,le⟩ := low rank f (fun j ↦ realMatrix W *ᵥ e j) rows
  exact (strict i).not_ge le

end GroupOptimization.GeneralDeltaIP.Terrain
