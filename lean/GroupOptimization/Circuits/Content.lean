module

public import GroupOptimization.Circuits.Decomposition
public import Mathlib.Algebra.Order.Ring.Finset

/-!
# Removing common content

For two arrays of natural numbers we compare the maximum divided by
the gcd. A correspondence up to common scale need preserve neither
zeros nor multiplicities. This lets us use ordered minors even when
complementation makes sense only on injections.
-/

@[expose] public section

namespace GroupOptimization.Circuits

open Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def normalizedMax (f : ι → ℕ) : ℕ := univ.sup f / univ.gcd f

theorem normalizedMax_scale (f : ι → ℕ) {a : ℕ} (ha : a ≠ 0) :
    normalizedMax (fun i ↦ a * f i) = normalizedMax f := by
  rw [normalizedMax, normalizedMax, ← Finset.mul_sup₀, Finset.gcd_mul_left,
    normalize_eq, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero ha)]

theorem max_content_mono {f : ι → ℕ} {g : κ → ℕ}
    (h : ∀ i, f i ≠ 0 → ∃ j, f i = g j) :
    univ.sup f ≤ univ.sup g ∧ univ.gcd g ∣ univ.gcd f := by
  constructor
  · refine Finset.sup_le fun i _ ↦ ?_
    by_cases hz : f i = 0
    · exact hz ▸ Nat.zero_le _
    obtain ⟨j, hj⟩ := h i hz
    exact hj.trans_le (Finset.le_sup (f := g) (mem_univ j))
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    by_cases hz : f i = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨j, hj⟩ := h i hz
    rw [hj]
    exact gcd_dvd (mem_univ j)

/-- Only a correspondence between nonzero entries after scaling matters. -/
theorem normalizedMax_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    {f : ι → ℕ} {g : κ → ℕ}
    (h : ∀ i, f i ≠ 0 → ∃ j, a * f i = b * g j)
    (k : ∀ j, g j ≠ 0 → ∃ i, a * f i = b * g j) :
    normalizedMax f = normalizedMax g := by
  rw [← normalizedMax_scale f ha, ← normalizedMax_scale g hb]
  have lhs := max_content_mono (f := fun i ↦ a * f i) (g := fun j ↦ b * g j)
    fun i hi ↦ h i (right_ne_zero_of_mul hi)
  have rhs := max_content_mono (f := fun j ↦ b * g j) (g := fun i ↦ a * f i) (by
    intro j hj
    obtain ⟨i, hi⟩ := k j (right_ne_zero_of_mul hj)
    exact ⟨i, hi.symm⟩)
  unfold normalizedMax
  rw [le_antisymm lhs.1 rhs.1, Nat.dvd_antisymm rhs.2 lhs.2]

theorem content_ne_zero {f : ι → ℕ} (h : ∃ i, f i ≠ 0) : univ.gcd f ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  exact fun he ↦ hi (Finset.gcd_eq_zero_iff.mp he i (mem_univ _))

/-- An unnormalized entry is at most the common content times the ratio. -/
theorem entry_le (f : ι → ℕ) (i : ι) :
    f i ≤ univ.gcd f * normalizedMax f := by
  have hd : univ.gcd f ∣ univ.sup f := by
    classical
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup univ ⟨i, mem_univ _⟩ f
    rw [hj]
    exact gcd_dvd (mem_univ j)
  rw [normalizedMax, Nat.mul_div_cancel' hd]
  exact Finset.le_sup (f := f) (mem_univ i)

end GroupOptimization.Circuits
