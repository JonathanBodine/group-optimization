import GeneralDeltaIP.SiteConvexity.Reflect

/-! # Extremal representations on a small family are vertices

Two weights at least one permit a unit transfer, moving the represented
site by an integer vector. Thus at most one weight can be that large.
When the family has size at most half the total mass, this weight alone
supports reflection of the entire corresponding vertex.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Site

variable {r m : ℕ} {ι : Type} [Fintype ι] {v : ι → Fin r → ℤ}
  {z : Fin r → ℤ} {w : ι → ℝ}
  {F : (Fin r → ℤ) → ℤ}

private theorem Optimal.small_others (h : Optimal m F v z w)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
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
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 0 < m) (hc : 2 * Fintype.card ι ≤ m) :
    ∃ i, (m : ℝ) ≤ 2 * w i := by
  classical
  have hc' : 2 * (Fintype.card ι : ℝ) ≤ m := by exact_mod_cast hc
  have hp' : 0 < (m : ℝ) := by exact_mod_cast hp
  have hx : ∃ i, 1 ≤ w i := by
    by_contra! hn
    have hs : ∑ i, w i ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hn i).le
    rw [h.1.2.1] at hs
    simp at hs
    linarith
  obtain ⟨i, hi⟩ := hx
  have hs : ∑ k, w k ≤ ∑ k, ((1 : ℝ) + if k = i then w i else 0) := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : k = i
    · subst k
      simp
    · simpa [hk] using (h.small_others hm hi k hk).le
  rw [h.1.2.1, Finset.sum_add_distrib] at hs
  simp at hs
  exact ⟨i, by linarith⟩

theorem Optimal.gap_nonpos (h : Optimal m F v z w)
    (hm : ∀ x y z, x + y = (2 : ℤ) • z → 2 * F z ≤ F x + F y)
    (hp : 0 < m) (hc : 2 * Fintype.card ι ≤ m) : gap m F v z w ≤ 0 := by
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

end GroupOptimization.GeneralDeltaIP.Gain.Site
