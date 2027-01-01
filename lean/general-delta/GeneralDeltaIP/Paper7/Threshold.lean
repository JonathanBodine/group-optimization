import GeneralDeltaIP.Paper7.Types
import GeneralDeltaIP.WordApprox.Results
import GeneralDeltaIP.WordQuota.Results
import GeneralDeltaIP.WordTotals.Results

/-! # Dirichlet approximation and conformal cuts on the lattice -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix Finset

variable {N m r K L : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {ε : ℝ}

/-- Even when signed parts overlap, every correction within the
prescribed intervals still gives a conformal summand. -/
private theorem toggle (hf : Parts Y x f) (A : Finset (Fin m)) (s : Fin m → ℤ)
    (hs : ∀ i, (i ∈ A → -1 ≤ s i ∧ s i ≤ 0) ∧ (i ∉ A → 0 ≤ s i ∧ s i ≤ 1))
    {z : Fin N → ℤ} (box : SignedBox f univ s z) : Conformal x ((∑ i ∈ A, f i) + z) := by
  intro j
  let b := fun i => if i ∈ A then f i j else 0
  have bounds (i) :
      min 0 (f i j) ≤ b i + min 0 (s i * f i j) ∧
      b i + max 0 (s i * f i j) ≤ max 0 (f i j) := by
    by_cases hi : i ∈ A
    · have h := (hs i).1 hi
      rcases (by omega : s i = -1 ∨ s i = 0) with e | e <;> simp [b,hi,e]
      omega
    · have h := (hs i).2 hi
      rcases (by omega : s i = 0 ∨ s i = 1) with e | e <;> simp [b,hi,e]
  have lo := sum_le_sum (s := univ) fun i _ => (bounds i).1
  have hi := sum_le_sum (s := univ) fun i _ => (bounds i).2
  rw [sum_add_distrib] at lo hi
  have e : ∑ i, f i j = x j := by simpa only [Finset.sum_apply] using congrFun hf.total j
  have low : ∑ i, min 0 (f i j) = min 0 (x j) := by
    rcases le_total 0 (x j) with h | h
    · simp [min_eq_left h, fun i => min_eq_left ((hf.signs i j).1 h)]
    · simp only [min_eq_right h, fun i => min_eq_right ((hf.signs i j).2 h), e]
  have high : ∑ i, max 0 (f i j) = max 0 (x j) := by
    rcases le_total 0 (x j) with h | h
    · simp only [max_eq_right h, fun i => max_eq_right ((hf.signs i j).1 h), e]
    · simp [max_eq_left h, fun i => max_eq_left ((hf.signs i j).2 h)]
  have first : (∑ i ∈ A, f i) j = ∑ i, b i := by simp [b,Finset.sum_apply]
  rw [Pi.add_apply,first]
  exact ⟨low.symm.trans_le (lo.trans (add_le_add le_rfl (box j).1)),
    ((add_le_add le_rfl (box j).2).trans hi).trans_eq high⟩

theorem split_bound (r : ℕ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ B : ℕ, 0 < B ∧ ∀ {N : ℕ} (Y : Submodule ℤ (Fin N → ℤ))
      (W : Matrix (Fin r) (Fin N) ℤ), LongestTest Y W ε L → LatticeSplits Y W B := by
  obtain ⟨K,types⟩ := types r hL hε
  let δ := ε / ((K : ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have small : (K : ℝ) * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨B,hB,approx⟩ := approximate_counts K L hL δ hd
  refine ⟨B,hB,?_⟩
  intro N Y W test
  apply LatticeCuts.splits
  intro x hx p q n hp gain large
  have pos : 0 < n := hB.trans large
  obtain ⟨m,f,hf,count⟩ := types Y W test x hx (gain_ne pos hp gain)
  have round := test.rounded hx hf hd.le small
  let S := univ.image (readings W f)
  let g : Fin m → S := fun i => ⟨_, mem_image_of_mem (readings W f) (mem_univ i)⟩
  have size : Fintype.card S ≤ K := by rw [Fintype.card_coe]; exact count
  let mult := fun y => (univ.filter (fun i => g i = y)).card
  obtain ⟨j, b, hj, lt, dvd, close⟩ := approx size mult n large
  have proper : (j : ℝ) / n < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < n)]
    exact_mod_cast lt
  obtain ⟨A, s, u, signs, bound, box, selected, errors⟩ :=
    quota g b ((j : ℝ) / n) δ (by positivity) proper hd
      (fun y => (close y).1) (fun y => (close y).2.2)
  have total : ∑ i, readings W f i = (n : ℤ) • p := by
    rw [← gain, ← hf.total, mulVec_sum]
    rfl
  obtain ⟨w, eq, read⟩ := quota_reading g Subtype.val b A s u p pos dvd
    (fun y => (close y).2.1) total selected errors
  have hs (i) : -1 ≤ s i ∧ s i ≤ 1 := by
    by_cases h : i ∈ A
    · have := (signs i).1 h
      omega
    · have := (signs i).2 h
      omega
  obtain ⟨v,hv,hw,sub⟩ := round s u w hs (bound.trans size) box read
  refine ⟨_,j,hj,lt,Y.add_mem (Y.sum_mem (fun i _ => hf.mem i)) hv,?_,
    toggle hf.toParts A s signs sub⟩
  rw [mulVec_add,mulVec_sum,hw]
  exact eq

end GroupOptimization.GeneralDeltaIP.Paper.S7
