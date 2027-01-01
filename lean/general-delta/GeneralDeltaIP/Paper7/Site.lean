import GeneralDeltaIP.Paper7.Batch
import GeneralDeltaIP.SiteConvexity.Reflect
import GeneralDeltaIP.SiteConvexity.Sparse

/-! # Local midpoint convexity at scale 2(r+1)

We reuse the extremal weight argument in `Gain.Site`. The maximum excess is
taken over weighted representations, so including cost in Carathéodory
requires only the estimate 2(card − 1) ≤ m.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S7.Lattice

open Gain.Site
open private compact from GeneralDeltaIP.SiteConvexity.Compact
open private energy_eq from GeneralDeltaIP.SiteConvexity.Reflect

variable {r m : ℕ} {ι : Type} [Fintype ι] {v : ι → Fin r → ℤ}
  {z y : Fin r → ℤ} {w u : ι → ℝ}

def gap (m : ℕ) (F : (Fin r → ℤ) → ℝ) (v : ι → Fin r → ℤ) (z : Fin r → ℤ) (w : ι → ℝ) :=
  (m : ℝ) * F z - ∑ i, w i * (F ((m : ℤ) • v i) : ℝ)

def Optimal (m : ℕ) (F : (Fin r → ℤ) → ℝ) (v : ι → Fin r → ℤ)
    (z : Fin r → ℤ) (w : ι → ℝ) : Prop :=
  Feasible m v z w ∧ ∀ y u, Feasible m v y u →
    gap m F v y u ≤ gap m F v z w ∧
    (gap m F v y u = gap m F v z w → energy u ≤ energy w)

theorem exists_optimal (F : (Fin r → ℤ) → ℝ) (h : Feasible m v z w) :
    ∃ y u, Optimal m F v y u := by
  let g := fun p : (Fin r → ℤ) × (ι → ℝ) => gap m F v p.1 p.2
  let e := fun p : (Fin r → ℤ) × (ι → ℝ) => energy p.2
  have hf : Continuous (fun p : (Fin r → ℤ) × (ι → ℝ) => (F p.1 : ℝ)) :=
    (continuous_of_discreteTopology (f := fun u => (F u : ℝ))).comp continuous_fst
  have hg : Continuous g := (continuous_const.mul hf).sub
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).mul
      continuous_const)
  have he : Continuous e := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd).pow 2
  obtain ⟨p, hp, hmax⟩ := (compact m v).exists_isMaxOn ⟨(z,w), h⟩ hg.continuousOn
  have hc := (compact m v).inter_right (isClosed_eq hg (continuous_const (y := g p)))
  obtain ⟨q, ⟨hq, heq⟩, hbest⟩ := hc.exists_isMaxOn ⟨p, hp, rfl⟩ he.continuousOn
  change g q = g p at heq
  refine ⟨q.1, q.2, hq, fun y u hy => ?_⟩
  change g (y,u) ≤ g q ∧ (g (y,u) = g q → e (y,u) ≤ e q)
  rw [heq]
  exact ⟨hmax hy, fun h' => hbest ⟨hy, h'⟩⟩

variable {F : (Fin r → ℤ) → ℝ}

theorem Optimal.rigid (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hu : Feasible m v y u) (hle : ∀ i, u i ≤ 2 * w i) : u = w := by
  let b := fun i => 2 * w i - u i
  let x := (2 : ℤ) • z - y
  obtain ⟨h₁, e₁⟩ := h.2 y u hu
  obtain ⟨h₂, e₂⟩ := h.2 x b (h.1.reflect hu hle)
  have hg : 2 * gap m F v z w ≤ gap m F v y u + gap m F v x b := by
    have hc : 2 * (F z : ℝ) ≤ (F x : ℝ) + F y := by
      exact hm x y z ⟨b, h.1.reflect hu hle⟩ ⟨u, hu⟩ ⟨w, h.1⟩ (sub_add_cancel _ _)
    have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) m)
    unfold gap b
    simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  exact energy_eq (e₁ (by linarith)) (e₂ (by linarith))

private theorem Optimal.small_others (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    {i : ι} (hi : 1 ≤ w i) (j : ι) (hne : j ≠ i) : w j < 1 := by
  classical
  by_contra! hj
  let u := fun k => w k + (if k = i then 1 else 0) - (if k = j then 1 else 0)
  have hu : Feasible m v (z + v i - v j) u := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      have := h.1.1 k
      unfold u
      split_ifs with hki hkj <;> subst_vars <;> linarith
    · simp [u, Finset.sum_sub_distrib, Finset.sum_add_distrib, h.1.2.1]
    · intro l
      simp [u, sub_mul, add_mul, ite_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, h.1.2.2]
  have hle (k) : u k ≤ 2 * w k := by
    have := h.1.1 k
    unfold u
    split_ifs with hki hkj <;> subst_vars <;> linarith
  have he := congrFun (h.rigid hm hu hle) i
  simp [u, Ne.symm hne] at he

private theorem Optimal.heavy (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 4 ≤ m) (hc : 2 * Fintype.card ι ≤ m + 2) :
    ∃ i, (m : ℝ) ≤ 2 * w i := by
  classical
  have hc' : 2 * (Fintype.card ι : ℝ) ≤ m + 2 := by exact_mod_cast hc
  have hp' : 4 ≤ (m : ℝ) := by exact_mod_cast hp
  have hx : ∃ i, 1 ≤ w i := by
    by_contra! hn
    have hs : ∑ i, w i ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hn i).le
    rw [h.1.2.1] at hs
    simp at hs
    linarith
  obtain ⟨i, hi⟩ := hx
  have hs : ∑ k, w k ≤ ∑ k, ((1 : ℝ) + if k = i then w i - 1 else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = i
    · subst k
      simp only [ite_true]
      linarith
    · simpa [hk] using (h.small_others hm hi k hk).le
  rw [h.1.2.1, Finset.sum_add_distrib] at hs
  simp at hs
  exact ⟨i, by linarith⟩

theorem Optimal.gap_nonpos (h : Optimal m F v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 4 ≤ m) (hc : 2 * Fintype.card ι ≤ m + 2) : gap m F v z w ≤ 0 := by
  classical
  obtain ⟨i, hi⟩ := h.heavy hm hp hc
  let u : ι → ℝ := fun j => if j = i then m else 0
  have hu : Feasible m v ((m : ℤ) • v i) u := by
    refine ⟨fun j => by unfold u; split <;> positivity, by simp [u], ?_⟩
    intro l
    simp [u, ite_mul]
  have he : u = w := h.rigid hm hu (by
    intro j
    by_cases hj : j = i
    · simpa [u, hj] using hi
    · simpa [u, hj] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (h.1.1 j))
  have hz : z = (m : ℤ) • v i := by
    funext l
    apply Int.cast_injective (α := ℝ)
    rw [← h.1.2.2, ← hu.2.2, he]
  rw [hz, ← he]
  simp [gap, u, ite_mul]

theorem bound (hw : Feasible m v z w)
    (hm : ∀ x y z, (∃ a, Feasible m v x a) → (∃ b, Feasible m v y b) →
      (∃ c, Feasible m v z c) → x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 4 ≤ m) (hc : 2 * Fintype.card ι ≤ m + 2) :
    (m : ℝ) * F z ≤ ∑ i, w i * F ((m : ℤ) • v i) := by
  obtain ⟨y, a, h⟩ := exists_optimal F hw
  exact sub_nonpos.mp ((h.2 _ _ hw).1.trans (h.gap_nonpos hm hp hc))

end GroupOptimization.GeneralDeltaIP.Paper.S7.Lattice
