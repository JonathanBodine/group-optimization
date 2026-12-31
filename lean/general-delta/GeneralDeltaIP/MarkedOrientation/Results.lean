import GeneralDeltaIP.SignedCopies.Stack
import GeneralDeltaChallenges.PositivePacking

/-!
# Reorienting columns at a feasible word

Complement the coordinates selected by the word `z`. This exchanges `z`
with the zero word and translates gains by the fixed vector `-W z`,
so every pair witnessing a width bound still does so after reorientation.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open SignedCopies Matrix Finset

variable {N h r : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {z x : Fin N → ℤ}

/-- The sign is negative exactly on the selected coordinates of a binary word. -/
def around (z : Fin N → ℤ) : Fin N → ℤ := fun i ↦ 1 - 2 * z i

theorem around_unit (bz : ∀ i, z i = 0 ∨ z i = 1) : ∀ i, |around z i| = 1 := by
  intro i
  rcases bz i with e | e <;> norm_num [around, e]

private theorem around_bits (bz : ∀ i, z i = 0 ∨ z i = 1)
    (bx : ∀ i, x i = 0 ∨ x i = 1) :
    ∀ i, (z + around z * x) i = 0 ∨ (z + around z * x) i = 1 := by
  intro i
  rcases bz i with e | e <;> rcases bx i with f | f <;> norm_num [around, e, f]

/-- Undo the coordinate change on a binary word in the reoriented kernel. -/
theorem around_word (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    (bx : ∀ i, x i = 0 ∨ x i = 1) (hx : orient T (around z) *ᵥ x = 0) :
    (∀ i, (z + around z * x) i = 0 ∨ (z + around z * x) i = 1) ∧
      T *ᵥ (z + around z * x) = 0 := by
  refine ⟨around_bits bz bx, ?_⟩
  rw [mulVec_add, ht, zero_add]
  rw [orient_mul] at hx
  exact hx

private theorem around_site (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    {v : Fin r → ℝ} (hv : v ∈ sites T W univ 1) :
    v - realGain (W *ᵥ z) ∈ sites (orient T (around z)) (orient W (around z)) univ 1 := by
  obtain ⟨p, ⟨x, _, bx, xt, xw⟩, rfl⟩ := hv
  have diff : (fun i ↦ around z i * (z + around z * x) i) = x - z := by
    funext i
    rcases bz i with e | e <;> simp [around, e]
    ring
  refine ⟨p - W *ᵥ z, ⟨z + around z * x, fun i hi ↦ by simp at hi,
    around_bits bz bx, ?_, ?_⟩, ?_⟩
  · rw [orient_mul, diff, mulVec_sub, xt, ht, sub_zero]
  · rw [orient_mul, diff, mulVec_sub, xw]
    simp
  · funext i
    simp [realGain]

/-- Translation cancels in the directional width of each witness pair. -/
theorem around_wide {K : ℝ} (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    (w : Wide (sites T W univ 1) K) :
    Wide (sites (orient T (around z)) (orient W (around z)) univ 1) K := by
  intro a ha
  obtain ⟨v, hv, u, hu, bound⟩ := w a ha
  refine ⟨_, around_site bz ht hv, _, around_site bz ht hu, ?_⟩
  rwa [sub_sub_sub_cancel_right]

end GroupOptimization.GeneralDeltaIP.Gain
