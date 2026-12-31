import GeneralDeltaIP.WordExchange.Pair
import GeneralDeltaIP.WordEnergy.Results
import GeneralDeltaIP.WordOptimal.Results

/-! # Boundedly many gains in a maximum partition

Two different gains agreeing modulo L Q (Q+1) admit a signed exchange
that strictly reduces the sum of the squared norms while retaining
the number of parts.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset Exchange

theorem Exchange.distinct {N h r m L Q : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {f : Fin m → Fin N → ℤ}
    {ε : ℝ} (hz : ∀ l, z l = 0 ∨ z l = 1) (hf : Partition T z f)
    (low : ∀ g : Fin m → Fin N → ℤ, Partition T z g →
      ∑ i, energy (readings W f i) ≤ ∑ i, energy (readings W g i))
    (round : OnParts T W f 2 L ε) (hL : 0 < L) (hQ : 2 < Q)
    (small : 1 / (Q : ℝ) ≤ ε) (i j : Fin m)
    (cong : ∀ t, ((L * Q * (Q+1) : ℕ) : ℤ) ∣ readings W f i t - readings W f j t) :
    readings W f i = readings W f j := by
  by_contra ne
  have ij : i ≠ j := fun e ↦ ne (congrArg (readings W f) e)
  obtain ⟨J,p,hJ,diff,hi,hj,drop⟩ := exchange_fraction hL hQ ne cong
  have tiny := (one_div_le_one_div_of_le (show (0 : ℝ) < Q by exact_mod_cast (by omega : 0 < Q))
    (show (Q : ℝ) ≤ J by exact_mod_cast hJ)).trans small
  obtain ⟨u,ht,hw,box⟩ := pair round (by omega : 0 < J) tiny diff
  have bound := low _ (exchange (W := W) ij hz hf ht (by rw [hw]; exact hi)
    (by rw [hw]; exact hj) box)
  have value := account ij u f (fun x ↦ energy (W *ᵥ x))
  simp only [mulVec_add,mulVec_sub,hw] at value
  unfold readings at bound drop
  omega

theorem mod_count {m r M : ℕ} (hM : 0 < M) (v : Fin m → Fin r → ℤ)
    (inj : ∀ i j, (∀ t, (M : ℤ) ∣ v i t - v j t) → v i = v j) :
    (univ.image v).card ≤ M ^ r := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let code : (Fin r → ℤ) → Fin r → ZMod M := fun x t ↦ x t
  have bound : (univ.image v).card ≤ (univ : Finset (Fin r → ZMod M)).card := by
    refine card_le_card_of_injOn code (fun _ _ ↦ mem_univ _) ?_
    intro x hx y hy same
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine inj i j fun t ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_
    rw [Int.cast_sub, sub_eq_zero]
    exact congrFun same t
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card] using bound

theorem typeReduction : TypeReduction := by
  intro a d round
  obtain ⟨ε,L,hε,hL,apply⟩ := round 2
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / ε)
  let Q := q + 3
  have hQ : 2 < Q := by unfold Q; omega
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hs : 1 / (Q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hQ',mul_comm]
    exact (div_le_iff₀ hε).mp (hq.le.trans (by exact_mod_cast (show q ≤ Q by unfold Q; omega)))
  let M := L * Q * (Q + 1)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M ^ a,?_⟩
  intro N h r T W hr stack z hz ht hne
  obtain ⟨m,f,hf,low⟩ := optimal_parts T W z hz ht hne
  refine ⟨m,f,hf,le_trans (mod_count hM _ ?_) (Nat.pow_le_pow_right hM hr)⟩
  exact Exchange.distinct hz hf.toPartition low (apply T W hr stack z hz ht f hf) hL hQ hs

end GroupOptimization.GeneralDeltaIP.Gain
