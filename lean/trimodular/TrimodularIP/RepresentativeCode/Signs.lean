import TrimodularIP.Representatives.Consistency
import GroupOptimization.GroupConstrainedIP.Lemmas.Signing.SignProgram

/-! # Computing signs for the input equations of Lemma 4.6

The sign reader of Paper II projects to the rational kernel and uses the first
nonzero entry in each row. Here its input is the matrix of exchange readings.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode

open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {m n p : ℕ} {M : Mat ℤ m n}


def SignedSolution (M : Mat ℤ m n) (σ : Fin n → ℤ) :=
  (∀ j, IsSign (σ j)) ∧ M *ᵥ σ = 0

def TwoTerms (M : Mat ℤ m n) :=
  ∀ i, (∀ j, M i j = 0) ∨ ∃ a b, a ≠ b ∧ IsSign (M i a) ∧ IsSign (M i b) ∧
    ∀ j, j ≠ a → j ≠ b → M i j = 0

theorem active (h : ∃ σ, SignedSolution M σ) : Resign.Active (overQ M) := by
  obtain ⟨σ,hs,he⟩ := h
  refine ⟨fun j ↦ (σ j : ℚ),?_,fun j ↦ Int.cast_ne_zero.mpr (hs j).ne⟩
  ext i
  have hh := congrFun he i
  simp only [mulVec,dotProduct,Pi.zero_apply] at hh
  simpa [overQ,mulVec,dotProduct] using congrArg (Int.cast : ℤ → ℚ) hh

def signs (M : Mat ℤ m n) (h : ∃ σ, SignedSolution M σ) (i : Fin n) : ℤ :=
  Resign.sign (Resign.negative (active h) i)

theorem isSign_signs (M : Mat ℤ m n) (h : ∃ σ, SignedSolution M σ) (i : Fin n) :
    IsSign (signs M h i) := by
  unfold signs Resign.sign IsSign
  split <;> simp

theorem two_sum {α : Type} [CommRing α] {A : Mat α m n} {i : Fin m} {a b : Fin n}
    (hab : a ≠ b) (hz : ∀ j, j ≠ a → j ≠ b → A i j = 0) (x : Fin n → α) :
    (A *ᵥ x) i = A i a * x a + A i b * x b := by
  change ∑ j, A i j * x j = _
  rw [← sum_subset (subset_univ ({a,b} : Finset (Fin n))) (by
    intro j _ hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    rw [hz _ hj.1 hj.2,zero_mul])]
  simp [hab]

theorem solve_signs (h : ∃ σ, SignedSolution M σ) (ht : TwoTerms M) :
    SignedSolution M (signs M h) := by
  refine ⟨isSign_signs _ _,?_⟩
  ext i
  rcases ht i with hi|⟨a,b,hab,ha,hb,hz⟩
  · simp [mulVec,dotProduct,hi]
  let P := Resign.project (overQ M)
  have he (j) : (M i a:ℚ) * P a j = (-(M i b):ℚ) * P b j := by
    have hh := congrFun (Resign.lands (overQ M) j) i
    rw [two_sum hab (fun l hl hl' ↦ by simp [overQ,hz l hl hl']),Pi.zero_apply] at hh
    change (M i a:ℚ) * P a j + (M i b:ℚ) * P b j = 0 at hh
    rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left hh
  have same (j) : P a j ≠ 0 ↔ P b j ≠ 0 := by
    have hh := congrArg (· = (0:ℚ)) (he j)
    simp [mul_eq_zero,ha.ne,hb.ne] at hh
    exact not_congr hh
  let H := active h
  have sel : Resign.first H a = Resign.first H b :=
    le_antisymm (Machine.le_pick (H.hits b) ((same _).mp (Machine.pick_spec (H.hits a))))
      (Machine.le_pick (H.hits a) ((same _).mpr (Machine.pick_spec (H.hits b))))
  have ht (z : ℤ) (hs : IsSign z) : (z:ℚ) = 0 ∨ (z:ℚ) = 1 ∨ (z:ℚ) = -1 := by
    rcases hs with rfl|rfl <;> simp
  have hh := Resign.same_sign (ht _ ha)
    (show -(M i b:ℚ) = 0 ∨ -(M i b:ℚ) = 1 ∨ -(M i b:ℚ) = -1 by simpa using ht _ hb.neg)
    ((same _).mpr (Machine.pick_spec (H.hits b))) (Machine.pick_spec (H.hits b)) (he _)
  rw [two_sum hab hz,Pi.zero_apply]
  apply Int.cast_injective (α := ℚ)
  push_cast
  change (M i a:ℚ) * Resign.sign (decide (P a (Resign.first H a) < 0)) +
    (M i b:ℚ) * Resign.sign (decide (P b (Resign.first H b) < 0)) = 0
  rw [sel]
  exact (eq_neg_iff_add_eq_zero.mp (hh.trans (neg_mul _ _)))

theorem signsCode {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {M : ∀ u, Mat ℤ (m u) (n u)}
    (hM : SP E (fun u ↦ .integerMatrix (M u))) (hn : SP E (fun u ↦ .idx (n u)))
    (h : ∀ u, ∃ σ, SignedSolution (M u) σ) :
    SP E (fun u ↦ .integerVector (signs (M u) (h u))) := by
  have hb := Resign.readProgram (M := fun u ↦ overQ (M u)) hM hn (fun u ↦ active (h u))
  refine hn.vector fun D l hi ↦ ?_
  have he := ((hb.pull l).get (i := fun j ↦ j.2) hi).holds
  refine (he.ite ((Run.oneQ D).negQ) (.oneQ D)).congr fun j ↦ ?_
  simp [signs,Resign.sign,apply_ite Value.rat]

end GroupOptimization.TrimodularIP.RepresentativeCode
