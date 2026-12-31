import GeneralDeltaIP.Exposure.Rows

/-! # The signed representatives read the unsigned markers modulo two -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Exposure

open Matrix Binary

variable {κ : Type} {r : ℕ} {A : Matrix (Fin r) κ ℤ}
  {T : Matrix (Fin 2) κ ℤ} {J : Fin r → κ} {a : Fin 3 → κ}
  {S P : Submodule ℚ (κ → ℚ)}

theorem Exposes.reduce (he : Exposes T a) (i : Fin 2) (j : Fin 3) :
    (T i (a j) : ZMod 2) = (triangle i j : ZMod 2) := by
  obtain ⟨s, hs, h⟩ := he j
  have hs' : (s : ZMod 2) = 1 := by rcases hs with rfl | rfl <;> decide
  rw [h, Int.cast_mul, hs', one_mul]

theorem Exposes.injective (he : Exposes T a) : Function.Injective a := by
  have hh : ∀ j k, (∀ i, (triangle i j : ZMod 2) = (triangle i k : ZMod 2)) → j = k := by
    decide
  intro j k hjk
  apply hh
  intro i
  rw [← he.reduce, ← he.reduce, hjk]

theorem Chart.disjoint (hc : Chart S P J A T) (he : Exposes T a) :
    ∀ i j, J i ≠ a j := by
  have hh : ∀ j, ∃ i, (triangle i j : ZMod 2) ≠ 0 := by decide
  intro i j hij
  obtain ⟨k, hk⟩ := hh j
  apply hk
  rw [← he.reduce, ← hij, hc.cleared, Int.cast_zero]

theorem Chart.private_entry (hc : Chart S P J A T)
    (t : Fin r → ZMod 2) (x y : ZMod 2) (i : Fin r) :
    word A T t x y (.inl (J i)) = t i := by
  have h (j) : A j (J i) = if j = i then 1 else 0 := by
    simpa [Matrix.one_apply] using congrArg (fun M => M j i) hc.identity
  simp [word, hc.cleared, h]

theorem Chart.read_markers (hc : Chart S P J A T) (he : Exposes T a) :
    ∀ b ∈ Binary.rowSpace (augmented A T),
      (∀ i, b (.inl (J i)) = 0) → ∀ j, b (.inr j) = b (.inl (a j)) := by
  intro b hb hzero j
  obtain ⟨t, x, y, rfl⟩ := mem_augmented.mp hb
  have ht : t = 0 := funext fun i => (hc.private_entry t x y i).symm.trans (hzero i)
  subst t
  fin_cases j <;> simp [word, he.reduce, triangle, Fin.ext_iff]

end GroupOptimization.GeneralDeltaIP.Exposure
