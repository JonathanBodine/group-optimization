import GeneralDeltaIP.HeightLayers.Peel
import GeneralDeltaIP.HeightIntervals.Interpolate

/-! # Certified height layers in a binary word -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

open private peel clip clip_int from GeneralDeltaIP.HeightLayers.Peel

theorem layersOf (interp : Interpolate) : Layers := by
  intro n D ok x p bits hx ints v m
  induction m generalizing x p with
  | zero =>
    intro _
    refine ⟨fun _ ↦ 0,fun i ↦ Fin.elim0 i,fun i ↦ ?_⟩
    rcases bits i with h|h <;> simp [h]
  | succ m ih =>
    intro big
    rw [Nat.cast_succ] at big
    obtain ⟨y,by',hy⟩ := peel interp ok bits hx ints
    have nz : y ≠ 0 := by
      intro h
      have hz : realGain y = 0 := by ext; simp [realGain,h]
      rw [hz] at hy
      have c : clip (p v) = 0 := congrFun (ok.unique _ _ _ hy D.zero) v
      unfold clip at c
      have : (0 : ℝ) ≤ m := by positivity
      rcases le_total 0 (p v) with hv|hv
      · rw [abs_of_nonneg hv] at big
        grind
      rw [abs_of_nonpos hv] at big
      grind
    have diff : D.Realizes (realGain (x-y)) (p - clip ∘ p) := by
      rw [show realGain (x-y) = realGain x - realGain y by ext; simp [realGain]]
      exact Atlas.sub hx hy
    have rem (i) : (x-y) i = 0 ∨ (x-y) i = 1 := by
      rw [Pi.sub_apply]
      specialize bits i
      specialize by' i
      omega
    have ip : D.Integral (p - clip ∘ p) := by
      intro w
      obtain ⟨a,ha⟩ := ints w
      obtain ⟨b,hb⟩ := clip_int a
      exact ⟨a-b,by simp [ha,hb]⟩
    have room : (m : ℝ) ≤ |(p - clip ∘ p) v| := by
      have le : |clip (p v)| ≤ 1 := by rw [abs_le]; unfold clip; grind
      simpa only [Pi.sub_apply,Function.comp_apply] using
        (show (m : ℝ) ≤ |p v - clip (p v)| by linarith [abs_sub_abs_le_abs_sub (p v) (clip (p v))])
    obtain ⟨f,hf,count⟩ := ih (x-y) _ rem diff ip room
    refine ⟨Fin.cons y f,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨fun i ↦ by specialize bits i; specialize by' i; omega,nz,_,hy⟩
      | succ j => simpa only [Fin.cons_succ] using hf j
    intro i
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    specialize count i
    rw [Pi.sub_apply] at count
    omega

theorem layers : Layers := layersOf interpolate

end GroupOptimization.GeneralDeltaIP.Terrain
