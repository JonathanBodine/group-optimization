import GeneralDeltaIP.AstraPacking.Corner

/-! # A private center bit can be set to the majority on the three terminals -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
open Finset Packing
open scoped Classical

variable {V G R I : Type} [AddCommGroup G] [Fintype R] [DecidableEq R] [DecidableEq V]
  [Fintype I] {A B : Finset R} {U : Finset (Finset R)} {a : R → G} {P : Page G}
  {t : Transfer}

def middle (x : Fin 3 → ℤ) := if x 0 = x 1 then x 0 else x 2

def axis (j : Fin 3) : Transfer := Corner.delta (Pi.single j 1)

variable {x : Fin 3 → ℤ} {j : Fin 3}

theorem mid_bit (bits : ∀ i, x i = 0 ∨ x i = 1) : middle x = 0 ∨ middle x = 1 := by
  unfold middle
  split
  · exact bits 0
  · exact bits 2

theorem agree (bits : ∀ i, x i = 0 ∨ x i = 1) (odd : x j ≠ middle x)
    (k : Fin 3) (ne : k ≠ j) : x k = middle x := by
  have := bits 0
  have := bits 1
  have := bits 2
  unfold middle at *
  fin_cases j <;> fin_cases k <;> simp at ne odd ⊢ <;> grind

theorem read (bits : ∀ i, x i = 0 ∨ x i = 1) (odd : x j ≠ middle x) :
    Corner.delta x = (x j - middle x) • axis j := by
  have id (k : Fin 3) :
      x k = middle x + (x j - middle x) * (Pi.single j 1 : Transfer) k := by
    by_cases h : k = j
    · simp [h]
    · simp [h,agree bits odd k h]
  ext k
  simp only [axis,Corner.delta,Pi.smul_apply,smul_eq_mul]
  rw [id (k-1),id k]
  ring

theorem add_up {g : G} (bits : ∀ i, x i = 0 ∨ x i = 1)
    (ok : P.allow (Corner.delta x) g) :
    (∑ j, if x j ≠ middle x then g else 0) = g := by
  by_cases h : ∃ j, x j ≠ middle x
  · obtain ⟨j,odd⟩ := h
    rw [sum_eq_single j,ite_eq_left odd]
    · exact fun k _ ne ↦ ite_eq_right (not_not.mpr (agree bits odd k ne))
    · simp
  push Not at h
  have zero : Corner.delta x = 0 := by
    funext i
    simp only [Corner.delta,h,sub_self,Pi.zero_apply]
  rw [zero] at ok
  rw [P.trivial _ ok]
  simp

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
