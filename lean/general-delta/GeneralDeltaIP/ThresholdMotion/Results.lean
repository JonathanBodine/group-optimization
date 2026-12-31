import GeneralDeltaChallenges.Implications

/-! # Simultaneous thresholds of a signed motion

Each layer between successive absolute values uses the same threshold for
both signs. Its signed reward is nonpositive by the bound on pairs.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Motion

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

private theorem threshold_layers (h c : V → ℚ)
    (bound : ∀ t : ℚ, 0 ≤ t → ∑ i ∈ univ.filter (fun i ↦ t < h i), c i ≤ 0)
    (S : Finset V) (b : ℚ) (hb : 0 ≤ b) (mem : ∀ i, i ∈ S ↔ b < h i) :
    ∑ i ∈ S, c i * (h i - b) ≤ 0 := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨j, hj, low⟩ := S.exists_min_image h hs
    have step := (mem j).mp hj
    let U := univ.filter (fun i ↦ h j < h i)
    have tail (i) : i ∈ U ↔ h j < h i := by simp [U]
    have sub : U ⊂ S := by
      refine ⟨fun i hi ↦ (mem i).mpr (step.trans ((tail i).mp hi)), ?_⟩
      exact fun rev ↦ (lt_irrefl _) ((tail j).mp (rev hj))
    have first : ∑ i ∈ S, c i ≤ 0 := by
      have eq : S = univ.filter (fun i ↦ b < h i) := by ext i; simp [mem]
      rw [eq]
      exact bound b hb
    have split : ∑ i ∈ S, c i * (h i - b) =
        (∑ i ∈ S, c i) * (h j - b) + ∑ i ∈ U, c i * (h i - h j) := by
      rw [sum_mul, sum_subset sub.1, ← sum_add_distrib]
      · exact sum_congr rfl (fun i _ ↦ by ring)
      intro i hi out
      rw [(low i hi).antisymm (le_of_not_gt (mt (tail i).mpr out)), sub_self, mul_zero]
    rw [split]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg first (sub_nonneg.mpr step.le))
      (ih U sub (h j) (hb.trans step.le) tail)

theorem thresholds : Thresholds := by
  intro V _ R a T control v ok pins
  let c (i : V) : ℚ := (if 0 < v i then (a i : ℚ) else 0) -
    (if v i < 0 then (a i : ℚ) else 0)
  have bound (t : ℚ) (ht : 0 ≤ t) :
      ∑ i ∈ univ.filter (fun i ↦ t < |v i|), c i ≤ 0 := by
    let S := univ.filter (fun i ↦ t < |v i|)
    let P := S.filter (fun i ↦ 0 < v i)
    let N := S.filter (fun i ↦ v i < 0)
    have pos (i) : i ∈ P ↔ t < v i := by
      simp only [P, S, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h, p⟩ ↦ (abs_of_pos p) ▸ h, fun h ↦
        ⟨h.trans_le (le_abs_self _), ht.trans_lt h⟩⟩
    have neg (i) : i ∈ N ↔ t < -v i := by
      simp only [N, S, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h, n⟩ ↦ (abs_of_neg n) ▸ h, fun h ↦
        ⟨h.trans_le (neg_le_abs _), neg_pos.mp (ht.trans_lt h)⟩⟩
    have sub : S ⊆ R.changed := by
      intro i hi
      by_contra out
      have h := (mem_filter.mp hi).2
      rw [ok.1 i out, abs_zero] at h
      exact ht.not_gt h
    have valid : pair R P N := by
      refine ⟨⟨(filter_subset _ S).trans sub, ?_⟩, ⟨(filter_subset _ S).trans sub, ?_⟩, ?_⟩
      · exact fun i j e hi ↦ (pos j).mpr (((pos i).mp hi).trans_le (ok.2.1 i j e))
      · exact fun i j e hj ↦ (neg i).mpr (((neg j).mp hj).trans_le (neg_le_neg (ok.2.1 i j e)))
      intro i j e hi
      apply (neg j).mpr
      linarith [(pos i).mp hi, ok.2.2 i j e]
    have dis : Disjoint P T := Finset.disjoint_left.mpr fun i hi hT ↦
      (pins i hT).not_gt (ht.trans_lt ((pos i).mp hi))
    simp only [c, sum_sub_distrib, ← sum_filter, sub_nonpos]
    exact_mod_cast control P N valid dis
  let S := univ.filter (fun i ↦ 0 < |v i|)
  have mem (i) : i ∈ S ↔ 0 < |v i| := by simp [S]
  have layers := threshold_layers (fun i ↦ |v i|) c bound S 0 le_rfl mem
  rw [sum_subset (subset_univ S)] at layers
  · refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ ?_) layers
    rcases lt_trichotomy (v i) 0 with n | z | p
    · simp [c, n, n.not_gt, abs_of_neg n]
    · simp [c, z]
    simp [c, p, p.not_gt, abs_of_pos p]
  intro i _ out
  have z := (le_of_not_gt (mt (mem i).mpr out)).antisymm (abs_nonneg (v i))
  rw [z, sub_zero, mul_zero]

end GroupOptimization.GeneralDeltaIP.Stable.Motion
