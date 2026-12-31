import GeneralDeltaIP.Interpolation.Means
import GeneralDeltaIP.Penalty.Midpoint
import GeneralDeltaIP.SiteConvexity.Basic

/-! # From a labelled half-step to exact interpolation

Only the half-step and reachability of all sites constrain the period.
This implication also applies to periods obtained by a different argument.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N h r d m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
  {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
  {γ : Fin N → G}

theorem Halves.interpolate (half : Halves T W γ m)
    (full : FullGains T W d) (hm : 0 < m)
    (hd : d.factorial * (Fintype.card G).factorial ∣ m) :
    InterpolationAt T W γ (4 * (r + 1) * m) := by
  intro I f t g c ι _ x w hx hp hw mean
  let l := 4 * (r+1)
  have hl : 0 < l := Nat.mul_pos (by decide) (Nat.succ_pos _)
  choose v hv using fun i ↦ (hx i).2.2.2
  have hs (i : ι) : Site T W γ m f t g ((l : ℤ) • v i) (x i) := by
    refine ⟨(hx i).2.1,(hx i).2.2.1,?_⟩
    rw [hv,← mul_smul,Nat.cast_mul,mul_comm (m : ℤ)]
  have hmean (j : Fin r) : ∑ i, w i * (v i j : ℝ) = 0 := by
    refine centered (v := fun i ↦ v i j) (u := fun i ↦ (W *ᵥ x i) j)
      (Nat.mul_pos hl hm) hw (mean j) ?_
    intro i
    exact congrFun (hv i) j
  obtain ⟨i,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.trans_ne one_ne_zero)
  obtain ⟨F,hF,hconv⟩ := minima T W γ d m f t g I c full hd half ⟨_,_,hs i⟩
  obtain ⟨y,⟨hy,hy',ht⟩,hc⟩ := (hF 0).1
  rw [smul_zero,add_zero] at ht
  have hprice : (price I c y : ℝ) ≤ ∑ i, w i * ((c ⬝ᵥ x i : ℤ) : ℝ) := by
    rw [← hc]
    apply (siteConvexity r F hconv v w hp hw hmean).trans
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (hp j)
    have h := (hF _).2 _ (hs j)
    rw [(price_in I c _ (hx j).1).1] at h
    exact_mod_cast h
  have ⟨hi,hlow⟩ := enforce_box hw hp (fun i ↦ (hx i).1) hprice
  exact ⟨y,hi,hy,hy',ht,hlow⟩

end GroupOptimization.GeneralDeltaIP.Gain
