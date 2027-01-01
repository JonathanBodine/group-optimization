import GeneralDeltaIP.Paper7.Threshold
import GeneralDeltaIP.Batching.Blocks
import GeneralDeltaIP.Batching.Lots

/-! # Lemma 7.2, Graver length from bounded conformal splitting

The complementary multisets can each be halved conformally. Their
half-gains cancel and their half-words form a proper zero-gain summand.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix Finset
open private primitive_dvd half_gain from GeneralDeltaIP.Halving.Results

variable {N r m B : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ}

private theorem half (sp : LatticeSplits Y W B) (hB : 0 < B)
    {u : Fin N → ℤ} (hu : u ∈ Y) (hW : W *ᵥ u ≠ 0) {z : Fin r → ℤ}
    (eq : W *ᵥ u = (2 * ((B * B.factorial : ℕ) : ℤ)) • z) :
    ∃ v ∈ Y, Conformal u v ∧ W *ᵥ v = ((B * B.factorial : ℕ) : ℤ) • z := by
  obtain ⟨p,q,n,hn,hq,hg⟩ := primitive_gain (W *ᵥ u) hW
  obtain ⟨k,g,hg',parts⟩ := sp u hu p q n hn hq hg
  choose w hw hb he using parts
  have gain (A : Finset (Fin k)) :
      W *ᵥ (∑ i ∈ A,g i) = ((∑ i ∈ A,w i : ℕ) : ℤ) • p := by
    rw [mulVec_sum,Nat.cast_sum,sum_smul]
    exact sum_congr rfl fun i _ => he i
  have ht := (gain univ).symm
  rw [hg'.total,eq] at ht
  obtain ⟨A,_,ha⟩ := half_lots univ w hB (fun i _ => ⟨hw i,hb i⟩) dvd_rfl
    (Nat.mul_pos hB (Nat.factorial_pos _)) (primitive_dvd hq ht)
  refine ⟨_, Y.sum_mem (fun i _ => hg'.mem i), hg'.subsum A, ?_⟩
  rw [gain]
  apply half_gain
  rw [← mul_smul, ← ht, ← ha, Nat.cast_mul, Nat.cast_ofNat]

private theorem short_block {Q : ℕ} (hq : 0 < Q) (hf : Parts Y x f)
    (zero : W *ᵥ x = 0) (large : Q ^ r < m) :
    ∃ A : Finset (Fin m), A.Nonempty ∧ (Aᶜ).Nonempty ∧
      ∃ z : Fin r → ℤ, W *ᵥ (∑ i ∈ A,f i) = (Q : ℤ) • z := by
  let _ : NeZero Q := ⟨hq.ne'⟩
  let a := fun (i : Fin m) (j : Fin r) => ((W *ᵥ f i) j : ZMod Q)
  have cast (A : Finset (Fin m)) (j : Fin r) :
      ((W *ᵥ (∑ i ∈ A,f i)) j : ZMod Q) = (∑ i ∈ A,a i) j := by
    simp [mulVec_sum, Finset.sum_apply, a]
  have sum : ∑ i, a i = 0 := by
    funext j
    rw [← cast, hf.total, zero]
    simp
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) large
  have ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨A,_,hna,hc,ha⟩ := GroupConstrainedIP.Stages.Balance.small_group ne sum
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at hc
  have hne : (Aᶜ).Nonempty := by
    apply card_pos.mp
    rw [card_compl,Fintype.card_fin]
    omega
  have div (j) : (Q : ℤ) ∣ (W *ᵥ (∑ i ∈ A,f i)) j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    rw [cast,ha]
    rfl
  choose z hz using div
  exact ⟨A,hna,hne,z,funext hz⟩

theorem graverLength (sp : LatticeSplits Y W B) (hB : 0 < B) : GraverLength Y W B := by
  intro x hx m f hf
  by_contra! large
  let M := B * B.factorial
  have hM : 0 < M := Nat.mul_pos hB (Nat.factorial_pos _)
  rw [mul_assoc] at large
  obtain ⟨A,ne,ne',z,eq⟩ := short_block (Q := 2*M) (by positivity) hf hx.2.1 large
  rw [Nat.cast_mul,Nat.cast_ofNat] at eq
  let u := ∑ i ∈ A, f i
  have hu : u ∈ Y := Y.sum_mem fun i _ => hf.mem i
  have hv : x-u ∈ Y := Y.sub_mem hx.1 hu
  have conf := hf.subsum A
  have nz : W *ᵥ u ≠ 0 := by
    intro h
    rcases hx.2.2.2 u hu h conf with h0|h0
    · exact hf.subsum_ne ne h0
    · apply hf.subsum_ne ne'
      have h : u + ∑ i ∈ Aᶜ, f i = x := (sum_add_sum_compl A f).trans hf.total
      rw [h0,add_eq_left] at h
      exact h
  have neg : W *ᵥ (x-u) = (2 * (M : ℤ)) • (-z) := by
    rw [mulVec_sub,hx.2.1,zero_sub,smul_neg,←eq]
  have nz' : W *ᵥ (x-u) ≠ 0 := by rw [mulVec_sub,hx.2.1,zero_sub]; exact neg_ne_zero.mpr nz
  obtain ⟨v,hv',cv,gv⟩ := half sp hB hu nz eq
  obtain ⟨w,hw,cw,gw⟩ := half sp hB hv nz' neg
  have val : W *ᵥ (v+w) = 0 := by rw [mulVec_add,gv,gw,smul_neg,add_neg_cancel]
  have box : Conformal x (v+w) := by
    intro i
    have h : min 0 (x i) ≤ u i ∧ u i ≤ max 0 (x i) := conf i
    have hv := cv i
    have hw := cw i
    simp only [Pi.sub_apply,Pi.add_apply] at hw ⊢
    omega
  have dub : W *ᵥ u = W *ᵥ v + W *ᵥ v := by
    rw [gv, show W *ᵥ u = _ from eq, mul_smul (2:ℤ), two_smul]
  rcases hx.2.2.2 _ (Y.add_mem hv' hw) val box with h|h
  · have e : v = 0 := by
      funext i
      have he : v i + w i = 0 := congrFun h i
      have hu : min 0 (x i) ≤ u i ∧ u i ≤ max 0 (x i) := conf i
      have h1 := cv i
      have h2 := cw i
      simp only [Pi.sub_apply,Pi.zero_apply] at h2 ⊢
      omega
    exact nz (by rw [dub,e,mulVec_zero,add_zero])
  · have e : v = u := by
      funext i
      have he : v i + w i = x i := congrFun h i
      have hu : min 0 (x i) ≤ u i ∧ u i ≤ max 0 (x i) := conf i
      have h1 := cv i
      have h2 := cw i
      simp only [Pi.sub_apply] at h2
      omega
    rw [e] at dub
    exact nz (add_left_cancel (show W *ᵥ u + W *ᵥ u = W *ᵥ u + 0 from by rw [add_zero]; exact dub.symm))

theorem longestSplitting : LongestSplitting := by
  intro r L ε _ hL hε _
  obtain ⟨B,hB,sol⟩ := split_bound r hL hε
  exact ⟨B,hB,fun Y W h => ⟨sol Y W h,graverLength (sol Y W h) hB⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S7
