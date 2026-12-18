module

public import GroupOptimization.Circuits.Basic

/-!
# Staying in an orthant

A perturbation can have either sign on each coordinate. Only the
coordinates at which it agrees strictly with the starting vector constrain
a positive step. Subtract until the first such coordinate vanishes.
-/

@[expose] public section

namespace GroupOptimization.Circuits

open Function Finset

variable {ι : Type} {x y z : ι → ℝ}

theorem Conforms.refl (x : ι → ℝ) : Conforms x x :=
  fun _ ↦ ⟨id, mul_self_nonneg _⟩

theorem Conforms.subset (h : Conforms x y) : support x ⊆ support y :=
  fun _ hi ↦ mt (h _).1 hi

theorem Conforms.trans (h : Conforms x y) (k : Conforms y z) : Conforms x z := by
  intro i
  refine ⟨(h i).1 ∘ (k i).1, ?_⟩
  by_cases hy : y i = 0
  · simp [(h i).1 hy]
  have pos := mul_self_pos.mpr hy
  apply nonneg_of_mul_nonneg_left _ pos
  rw [show x i * z i * (y i * y i) = x i * y i * (y i * z i) by ring]
  exact mul_nonneg (h i).2 (k i).2

theorem Conforms.scale (h : Conforms x y) {a : ℝ} (ha : 0 ≤ a) : Conforms (a • x) y := by
  intro i
  refine ⟨fun hi ↦ by simp [(h i).1 hi], ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_nonneg ha (h i).2

theorem Conforms.strict (h : Conforms x y) {i : ι} (hi : x i ≠ 0) : 0 < y i * x i := by
  have hj : y i ≠ 0 := h.subset hi
  rw [mul_comm]
  exact lt_of_le_of_ne (h i).2 (mul_ne_zero hi hj).symm

/-- The positive step, a saturated coordinate, and orthant preservation.
The direction need not conform on the other coordinates. -/
theorem boundary [Fintype ι] (hs : support y ⊆ support x)
    (hp : ∃ i, 0 < x i * y i) :
    ∃ (a : ℝ) (i : ι), 0 < a ∧ y i ≠ 0 ∧ x i = a * y i ∧ Conforms (x - a • y) x := by
  classical
  let s := univ.filter fun i ↦ 0 < x i * y i
  obtain ⟨j, hj⟩ := hp
  obtain ⟨i, hi, hm⟩ := s.exists_min_image (fun i ↦ x i / y i)
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hxy := (mem_filter.mp hi).2
  have hyi := right_ne_zero_of_mul hxy.ne'
  let a := x i / y i
  have ha : 0 < a := by
    rcases mul_pos_iff.mp hxy with ⟨u,v⟩ | ⟨u,v⟩
    · exact div_pos u v
    · exact div_pos_of_neg_of_neg u v
  refine ⟨a, i, ha, hyi, (div_mul_cancel₀ _ hyi).symm, fun k ↦ ⟨?_, ?_⟩⟩
  · intro hx
    have hy : y k = 0 := by
      by_contra h
      exact hs h hx
    simp [hx, hy]
  · change 0 ≤ (x k - a * y k) * x k
    by_cases ht : 0 < x k * y k
    · have hk : a ≤ x k / y k := hm k (mem_filter.mpr ⟨mem_univ _, ht⟩)
      rcases mul_pos_iff.mp ht with ⟨u,v⟩ | ⟨u,v⟩
      · exact mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ v).mp hk)) u.le
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr ((le_div_iff_of_neg v).mp hk)) u.le
    · rw [sub_mul, mul_assoc, mul_comm (y k)]
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt ht)).trans
        (mul_self_nonneg _))

/-- A direction of strictly smaller support can be oriented so that it
kills a coordinate and leaves a nonzero conforming vector. -/
theorem improve [Fintype ι] {U : Submodule ℝ (ι → ℝ)} (hx : x ∈ U) (hy : y ∈ U)
    (hn : y ≠ 0) (hs : support y ⊂ support x) :
    ∃ z ∈ U, z ≠ (0 : ι → ℝ) ∧ Conforms z x ∧ support z ⊂ support x := by
  have orient : ∃ w ∈ U, support w ⊂ support x ∧ ∃ i, 0 < x i * w i := by
    obtain ⟨i, hi⟩ := exists_coord hn
    have hxi : x i ≠ 0 := hs.1 hi
    rcases (mul_ne_zero hxi hi).lt_or_gt with ht | ht
    · exact ⟨-y, U.neg_mem hy, by simpa using hs, i, by simpa using neg_pos.mpr ht⟩
    exact ⟨y, hy, hs, i, ht⟩
  obtain ⟨w, hw, hsub, hp⟩ := orient
  obtain ⟨a, i, ha, hi, hz, hc⟩ := boundary hsub.1 hp
  refine ⟨x - a • w, U.sub_mem hx (U.smul_mem _ hw), ?_, hc, hc.subset, ?_⟩
  · intro he
    apply hsub.2
    rw [sub_eq_zero.mp he]
    intro j hj
    change a * w j ≠ 0 at hj
    exact right_ne_zero_of_mul hj
  · intro hback
    have hit : i ∈ support (x - a • w) := hback (hsub.1 hi)
    exact hit (sub_eq_zero.mpr hz)

/-- Minimal support in one orthant is elementary in the whole subspace. -/
theorem elementary_in_orthant [Fintype ι] {U : Submodule ℝ (ι → ℝ)}
    (hx : x ∈ U) (hn : x ≠ 0) : ∃ y, Elementary U y ∧ Conforms y x := by
  classical
  let p (n : ℕ) := ∃ y ∈ U, y ≠ (0 : ι → ℝ) ∧ Conforms y x ∧ (support y).ncard = n
  have h : ∃ n, p n := ⟨_, x, hx, hn, .refl x, rfl⟩
  obtain ⟨y, hy, hny, hc, he⟩ := Nat.find_spec h
  refine ⟨y, ⟨hny, hy, ?_⟩, hc⟩
  intro w hw hnw hs
  by_contra hne
  obtain ⟨z, hz, hnz, hc', hs'⟩ := improve hy hw hnw (hs.ssubset_of_ne hne)
  have le := Nat.find_min' h (show p (support z).ncard from ⟨z, hz, hnz, hc'.trans hc, rfl⟩)
  exact (Set.ncard_lt_ncard hs').not_ge (he ▸ le)

end GroupOptimization.Circuits
