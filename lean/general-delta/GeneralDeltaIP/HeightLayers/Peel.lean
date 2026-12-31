import GeneralDeltaChallenges.HeightBound

/-! # Peeling one disjoint binary word per unit of height -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

private def clip (x : ℝ) := min 1 (max (-1) x)

private theorem clip_odd (x : ℝ) : clip (-x) = - clip x := by
  unfold clip
  grind

private theorem clip_int (x : ℤ) : ∃ y : ℤ, clip x = y := by
  refine ⟨min 1 (max (-1) x),?_⟩
  simp [clip]

private theorem toward (a b : ℝ) :
    min 0 (a-b) ≤ clip a - clip b ∧ clip a - clip b ≤ max 0 (a-b) := by
  unfold clip
  grind

theorem Atlas.zero (D : Atlas n) : D.Realizes 0 0 := by
  constructor
  · intro v; simp
  intro j
  simp [reads,value]

theorem Atlas.sub {D : Atlas n} {x y : Fin n → ℝ} {p q : D.V → ℝ}
    (u : D.Realizes x p) (v : D.Realizes y q) : D.Realizes (x-y) (p-q) := by
  constructor
  · intro w
    simp only [Pi.sub_apply,u.1 w,v.1 w]
    ring
  intro j
  rw [reads,dotProduct_sub,← reads,← reads,u.2 j,v.2 j]
  simp only [value,Pi.sub_apply]
  ring

private theorem peel (interp : Interpolate) {D : Atlas n} (ok : D.Valid)
    {x : Fin n → ℤ} {p : D.V → ℝ} (bits : ∀ i, x i = 0 ∨ x i = 1)
    (hx : D.Realizes (realGain x) p) (ints : D.Integral p) :
    ∃ y : Fin n → ℤ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) ∧
      D.Realizes (realGain y) (clip ∘ p) := by
  have pos (i) : (0 : Fin n → ℤ) i ≤ x i := by
    change 0 ≤ x i
    rcases bits i with h|h <;> simp [h]
  apply ok.lattice (0 : Fin n → ℤ) x (clip ∘ p) pos
  · intro v
    simp [Function.comp,hx.1 v,clip_odd]
  · intro v
    obtain ⟨m,h⟩ := ints v
    rw [Function.comp_apply,h]
    exact clip_int m
  intro j
  let A := Achieves (D.z j) (realGain 0) (realGain x)
  have zero : A 0 := by
    refine ⟨0,fun i ↦ ?_,dotProduct_zero _⟩
    simpa [realGain] using pos i
  have full : A (D.value j p) := by
    refine ⟨realGain x,fun i ↦ ⟨?_,le_rfl⟩,hx.2 j⟩
    simpa [realGain] using pos i
  have le : min 0 (D.value j p) ≤ D.value j (clip ∘ p) ∧
      D.value j (clip ∘ p) ≤ max 0 (D.value j p) := toward _ _
  have lower : A (min 0 (D.value j p)) := by rcases min_choice 0 (D.value j p) with h|h <;> rw [h] <;> assumption
  have upper : A (max 0 (D.value j p)) := by rcases max_choice 0 (D.value j p) with h|h <;> rw [h] <;> assumption
  exact interp _ _ _ _ _ _ lower upper le.1 le.2

end GroupOptimization.GeneralDeltaIP.Terrain
