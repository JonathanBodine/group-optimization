import GeneralDeltaChallenges.GainHull
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # An integral slice through a wide finite hull

Take the floor of the midpoint of the first-coordinate range. Mix each
point with a point on the segment joining the two extrema, keeping one
quarter of the original point. This fixes the first coordinate and
preserves differences modulo the direction of that segment.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Flat

open Matrix

variable {n : ℕ} {S : Set (Fin (n+1) → ℝ)}

private theorem ends (fin : S.Finite) (wide : Wide S 4) :
    ∃ l ∈ S, ∃ u ∈ S, 4 ≤ u 0 - l 0 ∧ ∀ x ∈ S, l 0 ≤ x 0 ∧ x 0 ≤ u 0 := by
  classical
  let a : Fin (n+1) → ℤ := Pi.single 0 1
  have ha : a ≠ 0 := fun e ↦ by simpa [a] using congrFun e 0
  obtain ⟨v, hv, w, hw, hd⟩ := wide a ha
  have eq : realGain a = Pi.single 0 (1 : ℝ) := by
    funext i
    by_cases h : i = 0 <;> simp [realGain, a, h]
  rw [eq, single_dotProduct, one_mul, Pi.sub_apply] at hd
  have ne : fin.toFinset.Nonempty := ⟨v, fin.mem_toFinset.mpr hv⟩
  obtain ⟨l, hl, low⟩ := fin.toFinset.exists_min_image (fun x ↦ x 0) ne
  obtain ⟨u, hu, top⟩ := fin.toFinset.exists_max_image (fun x ↦ x 0) ne
  refine ⟨l, fin.mem_toFinset.mp hl, u, fin.mem_toFinset.mp hu, ?_, fun x hx ↦
    ⟨low x (fin.mem_toFinset.mpr hx), top x (fin.mem_toFinset.mpr hx)⟩⟩
  exact hd.trans (sub_le_sub (top v (fin.mem_toFinset.mpr hv)) (low w (fin.mem_toFinset.mpr hw)))

private theorem along {l u : Fin (n+1) → ℝ} (hl : l ∈ S) (hu : u ∈ S)
    {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a) (hb : a ≤ d) :
    l + a • (d⁻¹ • (u - l)) ∈ convexHull ℝ S := by
  have eq : l + a • (d⁻¹ • (u - l)) = (1 - a / d) • l + (a / d) • u := by
    rw [smul_smul, ← div_eq_mul_inv, smul_sub, sub_smul, one_smul]
    abel
  rw [eq]
  exact convex_convexHull ℝ S (subset_convexHull ℝ S hl) (subset_convexHull ℝ S hu)
    (sub_nonneg.mpr ((div_le_one hd).mpr hb)) (div_nonneg ha hd.le) (sub_add_cancel _ _)

theorem slice (fin : S.Finite) (wide : Wide S 4) :
    ∃ (t : ℤ) (e : Fin (n+1) → ℝ) (p : (Fin (n+1) → ℝ) → Fin (n+1) → ℝ),
      (∀ x ∈ S, p x ∈ convexHull ℝ S ∧ p x 0 = (t : ℝ)) ∧
      ∀ x ∈ S, ∀ y ∈ S, p x - p y = (1/4 : ℝ) • (x - y - (x 0 - y 0) • e) := by
  obtain ⟨l, hl, u, hu, width, bounds⟩ := ends fin wide
  let d := u 0 - l 0
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) width
  let e := d⁻¹ • (u - l)
  have he : e 0 = 1 := inv_mul_cancel₀ hd.ne'
  let t := ⌊(l 0 + u 0) / 2⌋
  let a (x : Fin (n+1) → ℝ) := (4 * (t : ℝ) - x 0) / 3 - l 0
  let p (x : Fin (n+1) → ℝ) := (1/4 : ℝ) • x + (3/4 : ℝ) • (l + a x • e)
  refine ⟨t, e, p, ?_, ?_⟩
  · intro x hx
    obtain ⟨lo, hi⟩ := bounds x hx
    have ha : 0 ≤ a x := by
      unfold a t
      linarith [Int.lt_floor_add_one ((l 0 + u 0) / 2)]
    have hb : a x ≤ d := by
      unfold a d t
      linarith [Int.floor_le ((l 0 + u 0) / 2)]
    refine ⟨convex_convexHull ℝ S (subset_convexHull ℝ S hx) (along hl hu hd ha hb)
      (by norm_num) (by norm_num) (by norm_num), ?_⟩
    simp only [p, a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    ring
  · intro x _ y _
    funext i
    simp only [p, a, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

end GroupOptimization.GeneralDeltaIP.Gain.Flat
