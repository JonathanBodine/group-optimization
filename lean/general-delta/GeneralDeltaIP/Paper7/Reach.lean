import GeneralDeltaIP.Paper7.Site
import GeneralDeltaIP.Penalty.Midpoint

/-! # Reachability on the convex hull of the gain sites

A rational linear retraction of the real line suffices for clearing the
coefficients of an integral site. The resulting integer coefficients need
not be nonnegative, since the box will be imposed separately.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Matrix Finset Gain Gain.Site

variable {ι : Type} [Fintype ι]

private theorem clear (w : ι → ℝ) :
    ∃ (n : ℤ) (d : ι → ℤ), 0 < n ∧
      ∀ (v : ι → ℤ) (z : ℤ), ∑ i, w i * (v i : ℝ) = (z : ℝ) →
      ∑ i, d i * v i = n * z := by
  let f := Algebra.linearMap ℚ ℝ
  have hf : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective
  obtain ⟨L, hL⟩ := f.exists_leftInverse_of_injective hf
  have h1 : L 1 = 1 := by simpa [f] using LinearMap.congr_fun hL 1
  let q := fun i => L (w i)
  let n := ∏ i, (q i).den
  have hn : 0 < n := prod_pos fun i _ => (q i).den_pos
  have den (i) : ∃ d : ℤ, (d : ℚ) = n * q i := by
    obtain ⟨k, hk⟩ := show (q i).den ∣ n from dvd_prod_of_mem _ (mem_univ i)
    refine ⟨(k : ℤ) * (q i).num, ?_⟩
    have eq := (div_eq_iff (by exact_mod_cast (q i).den_pos.ne' : ((q i).den : ℚ) ≠ 0)).mp
      (Rat.num_div_den (q i))
    rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, eq]
    ring
  choose d hd using den
  refine ⟨n, d, by exact_mod_cast hn, ?_⟩
  intro v z he
  have h : ∑ i, q i * (v i : ℚ) = (z : ℚ) := by
    have h' : ∑ i, v i • w i = z • (1 : ℝ) := by
      simpa only [zsmul_eq_mul, mul_one, mul_comm] using he
    apply_fun L at h'
    simp only [map_sum, map_zsmul, h1] at h'
    simpa only [zsmul_eq_mul, mul_one, mul_comm, q] using h'
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sum, Int.cast_mul, hd, Int.cast_natCast, mul_assoc, ← mul_sum, h]

variable {N h r a B m H : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G} {f : Fin h → ℤ} {t : Fin r → ℤ} {g : G}
  {v : ι → Fin r → ℤ} {x : ι → Fin N → ℤ}

theorem reach (ha : Fintype.card G ≤ a) (split : Splits T W B)
    (hm : m = a * B * (a * B).factorial) (hm' : 0 < m) (hH : 0 < H)
    (hx : ∀ i, Site T W γ m f t g ((H : ℤ) • v i) (x i))
    {z : Fin r → ℤ} {w : ι → ℝ} (hw : Feasible H v z w) :
    ∃ y, Site T W γ m f t g z y := by
  have hι : Nonempty ι := by
    by_contra! h
    have e := hw.2.1
    simp at e
    exact (Nat.cast_ne_zero.mpr hH.ne') e.symm
  obtain ⟨i⟩ := hι
  obtain ⟨n, d, hn, hd⟩ := clear w
  have hd1 : ∑ k, d k = n * H := by
    simpa using hd (fun _ => 1) H (by simpa using hw.2.1)
  have hd2 : ∑ k, d k • v k = n • z := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hd (fun k => v k j) (z j) (hw.2.2 j)
  let u := ∑ k, d k • (x k - x i)
  have hu : T *ᵥ u = 0 := by
    unfold u
    rw [mulVec_sum]
    exact sum_eq_zero fun k _ => by rw [mulVec_smul, mulVec_sub, (hx k).1, (hx i).1,
      sub_self, smul_zero]
  have hγ : label γ u = 0 := by
    unfold u
    rw [label_sum]
    exact sum_eq_zero fun k _ => by rw [label_smul, label_sub, (hx k).2.1, (hx i).2.1,
      sub_self, smul_zero]
  have hW : W *ᵥ u = ((m : ℤ) * H * n) • (z - (H : ℤ) • v i) := by
    calc
      W *ᵥ u = ∑ k, (m : ℤ) • (H : ℤ) • (d k • v k - d k • v i) := by
        unfold u
        rw [mulVec_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mulVec_smul, mulVec_sub, (hx k).2.2, (hx i).2.2, add_sub_add_left_eq_sub,
          ← smul_sub, ← smul_sub, smul_comm (d k), smul_comm (d k), smul_sub (d k)]
      _ = _ := by
        rw [← smul_sum, ← smul_sum, sum_sub_distrib, ← sum_smul, hd1, hd2,
          mul_smul n, ← smul_sub, ← mul_smul, ← mul_smul]
  obtain ⟨p, hp, hl, hg⟩ := transfer ha split (by positivity) hu hγ hW
  rw [← hm] at hg
  refine ⟨x i + p, ?_, ?_, ?_⟩
  · rw [mulVec_add, (hx i).1, hp, add_zero]
  · rw [label_add, (hx i).2.1, hl, add_zero]
  · rw [mulVec_add, (hx i).2.2, hg, smul_sub, add_assoc, add_sub_cancel]

end GroupOptimization.GeneralDeltaIP.Paper.S7
