import GeneralDeltaIP.Paper7.Parts
import GeneralDeltaIP.Paper7.Sparse

/-! # Removing the independence assumption in the longest-partition test -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open Gain Matrix Finset

variable {N m r L c : ℕ} {Y : Submodule ℤ (Fin N → ℤ)}
  {W : Matrix (Fin r) (Fin N) ℤ} {x : Fin N → ℤ} {f : Fin m → Fin N → ℤ} {ε δ : ℝ}

def Rounded (Y : Submodule ℤ (Fin N → ℤ)) (W : Matrix (Fin r) (Fin N) ℤ)
    (f : Fin m → Fin N → ℤ) (c L : ℕ) (δ : ℝ) : Prop :=
  ∀ (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ),
    (∀ i, -1 ≤ s i ∧ s i ≤ 1) → (univ.filter (fun i => s i ≠ 0)).card ≤ c →
    (∀ i, 0 ≤ b i ∧ b i ≤ δ) →
    (∑ i, (b i * (s i : ℝ)) • realGain (readings W f i)) = (L : ℝ) • realGain p →
    ∃ u ∈ Y, W *ᵥ u = (L : ℤ) • p ∧ SignedBox f univ s u

theorem LongestTest.rounded (test : LongestTest Y W ε L) (hx : x ∈ Y) (hf : Longest Y x f)
    (hd : 0 ≤ δ) (small : (c : ℝ) * δ ≤ ε) : Rounded Y W f c L δ := by
  intro s b p signs size box read
  let A := univ.filter fun i => s i ≠ 0
  have hs (i) (hi : i ∈ A) : |s i| = 1 := by
    have hn := (mem_filter.mp hi).2
    have h := signs i
    rcases (by omega : s i = 1 ∨ s i = -1) with e | e <;> simp [e]
  have bound : ∑ i ∈ A, b i ≤ ε := by
    calc
      _ ≤ ∑ _i ∈ A, δ := sum_le_sum fun i _ => (box i).2
      _ = (A.card : ℝ) * δ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ c * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast size) hd
      _ ≤ ε := small
  have eq : ∑ i ∈ A, (b i * (s i : ℝ)) • realGain (readings W f i) =
      (L : ℝ) • realGain p := by
    rw [← read]
    apply sum_subset (subset_univ A)
    intro i hi hn
    have e : s i = 0 := by_contra fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    simp [e]
  obtain ⟨D,u,sub,ind,pos,cost,gain⟩ := compress _ hs b (fun i _ => (box i).1) eq
  obtain ⟨z,hz,hg,hb⟩ := test x hx f hf D s u p ind (fun i hi => hs i (sub hi)) pos
    (cost.trans bound) gain
  refine ⟨z,hz,hg,fun j => ⟨?_,?_⟩⟩
  · exact (sum_le_sum_of_subset_of_nonpos (subset_univ D)
      (fun i _ _ => min_le_left ..)).trans (hb j).1
  · exact (hb j).2.trans (sum_le_sum_of_subset_of_nonneg (subset_univ D)
      (fun i _ _ => le_max_left ..))

end GroupOptimization.GeneralDeltaIP.Paper.S7
