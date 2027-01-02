import TrimodularIP.Algorithm.Common

/-!
# The loss row and the zero-gap branch (Lemma 3.5)

A coefficient of two forbids every positive integral reading in the
flagged set when the loss is at most one. This is used for fixed rows
and, at zero gap, for common rows of positive price.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open Circuits Matrix Finset Representatives
open scoped Classical

variable {ι : Type} [Fintype ι] {a b z : ι → ℝ} {J : Set ι} {g δ : ℝ}

def flags (J : Set ι) : ι → ℝ := fun i ↦ if i ∈ J then 2 else 0

omit [Fintype ι] in
theorem flags_nn (J : Set ι) : 0 ≤ flags J := by
  intro i
  simp [flags]
  split <;> norm_num

theorem flags_zero (h : ∀ i ∈ J, z i = 0) : flags J ⬝ᵥ z = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ J
  · simp [h _ hi]
  · simp [flags,hi]

theorem flags_vanish (hz : 0 ≤ z) (hint : ∃ r : ι → ℤ, z = realVec r)
    (hp : flags J ⬝ᵥ z ≤ 1) (i : ι) (hi : i ∈ J) : z i = 0 := by
  obtain ⟨r,rfl⟩ := hint
  have hle := (single_le_sum (f := fun j ↦ flags J j * realVec r j)
    (fun j _ ↦ mul_nonneg (flags_nn J j) (hz j)) (mem_univ i)).trans hp
  rw [show flags J i = 2 by simp [flags,hi],realVec_apply] at hle
  have hi' : 2 * r i ≤ 1 := by exact_mod_cast hle
  have hn : 0 ≤ r i := by exact_mod_cast (show (0:ℝ) ≤ (r i : ℝ) from hz i)
  simp [show r i = 0 by omega]

/-- The gap and the loss on positions no longer tight. -/
structure GapOK (g δ : ℝ) : Prop where
  nonnegative : 0 ≤ g
  small : δ = 0 ∨ 2 * δ < g

theorem GapOK.zero (hg : GapOK g δ) (hd : 0 ≤ δ) (hz : ¬0 < g) : g = 0 ∧ δ = 0 := by
  rcases hg.small with h|h <;> constructor <;> linarith [hg.nonnegative]

theorem GapOK.pos (hg : GapOK g δ) (hz : 0 < g) :
    0 < g - δ ∧ g ≤ 2 * (g - δ) := by
  rcases hg.small with h|h <;> constructor <;> linarith

def lossRate (b : ι → ℝ) (g δ : ℝ) :=
  if 0 < g then (g-δ)⁻¹ • b else flags {i | 0 < b i}

omit [Fintype ι] in
theorem lossRate_nn (hb : 0 ≤ b) (hg : GapOK g δ) : 0 ≤ lossRate b g δ := by
  unfold lossRate
  split
  · rename_i hp
    exact smul_nonneg (inv_nonneg.mpr (hg.pos hp).1.le) hb
  · exact flags_nn _

theorem lossRate_le (hb : 0 ≤ b) (hg : GapOK g δ) (hz : 0 ≤ z) (h : b ⬝ᵥ z ≤ g) :
    lossRate b g δ ⬝ᵥ z ≤ 2 := by
  unfold lossRate
  split
  · rename_i hp
    obtain ⟨hn,hb⟩ := hg.pos hp
    rw [smul_dotProduct,smul_eq_mul,inv_mul_le_iff₀ hn,mul_comm]
    exact h.trans hb
  · rename_i hp
    have he (i) (hi : 0 < b i) : z i = 0 := by
      have hl := (single_le_sum (f := fun i ↦ b i * z i)
        (fun j _ ↦ mul_nonneg (hb j) (hz j)) (mem_univ i)).trans h
      exact (nonpos_of_mul_nonpos_right (hl.trans (le_of_not_gt hp)) hi).antisymm (hz i)
    rw [flags_zero (J := {i | 0 < b i}) he]
    norm_num

theorem lossRate_budget (hb : 0 ≤ b) (hg : GapOK g δ) (hd : 0 ≤ δ) (hz : 0 ≤ z)
    (hint : ∃ r : ι → ℤ, z = realVec r) (hp : lossRate b g δ ⬝ᵥ z ≤ 1) :
    b ⬝ᵥ z + δ ≤ g := by
  unfold lossRate at hp
  split at hp
  · rename_i h
    rw [smul_dotProduct,smul_eq_mul,inv_mul_le_iff₀ (hg.pos h).1,mul_one] at hp
    linarith
  · rename_i h
    obtain ⟨rfl,rfl⟩ := hg.zero hd h
    have he : b ⬝ᵥ z = 0 := by
      apply sum_eq_zero
      intro i _
      rcases (show 0 ≤ b i from hb i).eq_or_lt with hi|hi
      · rw [← hi,zero_mul]
      · rw [flags_vanish hz hint hp i hi,mul_zero]
    rw [he,zero_add]

end GroupOptimization.TrimodularIP.UnitBox
