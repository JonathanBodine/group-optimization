import GeneralDeltaIP.InteriorStep.Scale
import GeneralDeltaIP.GainSteps.Results

/-!
# The two cases in the small-lift induction

One modulus serves the thin-support theorem, the interior conclusion
and batching. On the robust support the interior point has a larger
gain. A conformal partial step returns to the requested gain.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

private theorem divisible_direction {L M r : ℕ} (div : L ∣ M) (p : Fin r → ℤ) :
    ∃ q : Fin r → ℤ, (L : ℤ) • q = (M : ℤ) • p ∧
      (L : ℝ) • realGain q = (M : ℝ) • realGain p := by
  obtain ⟨b,rfl⟩ := div
  exact ⟨(b : ℤ) • p,by rw [Nat.cast_mul,mul_smul],
    by rw [realGain_scale,Nat.cast_mul,mul_smul]⟩

theorem interiorStep : InteriorStep := by
  intro a d lower split interior
  obtain ⟨B,hB,hs⟩ := split
  obtain ⟨c,J,hJ,inside⟩ := interior
  obtain ⟨ε,L,hε,hL,thin⟩ := thinReduction a d c lower
  let M := B * B.factorial * (L * J)
  have hm : 0 < M := Nat.mul_pos (Nat.mul_pos hB (Nat.factorial_pos B)) (Nat.mul_pos hL hJ)
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / ε)
  let k := q + 2
  have hk : 2 ≤ k := by unfold k; omega
  have pos : 0 < k := by omega
  have small : 1 / (2 * (k : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hε).mp (hq.le.trans (by exact_mod_cast (by omega : q ≤ 2*k)))
  refine ⟨1 / (2 * (k : ℝ)),M,by positivity,hm,?_⟩
  intro N h r T W hr s x p box ht hw
  obtain ⟨F,y,hy,margin,yt,yw⟩ := s.interior pos x p box ht hw
  by_cases loss : ∃ S : Finset (Fin N), S.card ≤ c ∧ gainRank T W (F \ S) ≤ a
  · obtain ⟨S,hc,rank⟩ := loss
    obtain ⟨u,hu,bound,ut,uw⟩ := rescale pos y p hy margin yt yw
    have dvd : L ∣ M := dvd_mul_of_dvd_right (dvd_mul_right ..) _
    obtain ⟨v,ve,vr⟩ := divisible_direction dvd p
    obtain ⟨z,_,hz,zt,zw⟩ := thin T W s F S hc rank u v hu
      (fun i ↦ ⟨(bound i).1,(bound i).2.trans small⟩) ut (uw.trans vr.symm)
    exact ⟨z,hz,zt,zw.trans ve⟩
  push Not at loss
  have rr : r = a + 1 := by
    have hi := (loss ∅ (by simp)).trans_le (gainRank_le T W _)
    omega
  subst r
  have robust (S : Finset (Fin N)) (hc : S.card ≤ c) : gainRank T W (F \ S) = a + 1 :=
    le_antisymm (gainRank_le ..) (loss S hc)
  have dvd : J ∣ k * M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left ..) _) _
  obtain ⟨v,ve,vr⟩ := divisible_direction dvd p
  obtain ⟨z,hz,zt,zw⟩ := inside T W s F robust y v hy margin yt (yw.trans vr.symm)
  have big : B * B.factorial + M ≤ k * M := by
    have le : B * B.factorial ≤ M := Nat.le_mul_of_pos_right _ (Nat.mul_pos hL hJ)
    exact (Nat.add_le_add_right le M).trans ((two_mul M).ge.trans (Nat.mul_le_mul_right M hk))
  have parts := hs T W (le_refl _) s.tu s.full s.pivot s.bound
  obtain ⟨u,ut,uw,sub⟩ := parts.advance_multiple hB z p (k*M) M zt (zw.trans ve)
    (dvd_mul_of_dvd_left (dvd_mul_left ..) _) big
  exact ⟨u,fun i ↦ by have := hz i; have := sub i; omega,ut,uw⟩

end GroupOptimization.GeneralDeltaIP.Gain
