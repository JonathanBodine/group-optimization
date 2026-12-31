import GeneralDeltaChallenges.Window
import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitRows

/-!
# Inward rounding in row space

A row of a zero-column matrix has image zero, so the radius-zero box
contains the center in that case as well. No bound on matrix entries is
needed. The argument follows the rounding step of TrimodularIP.Reduction.Window.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Window.Query

open Matrix Polyhedra IP GroupConstrainedIP

variable {I : Instance} {Δ : ℕ} {Q : Query I Δ}

theorem Valid.contains_center (h : Q.Valid) (i : Fin I.m) :
    (Q.lower i : ℚ) ≤ (overQ I.A *ᵥ Q.v.val) i ∧
    (overQ I.A *ᵥ Q.v.val) i ≤ (Q.upper i : ℚ) := by
  have hv : (overQ I.A *ᵥ Q.v.val) i ≤ (I.b i : ℚ) := h.vertex.1 i
  rw [lower, upper, Int.cast_min, le_min_iff]
  by_cases hn : I.n = 0
  · have hz : Q.v.val = 0 := funext fun j ↦ by have := j.isLt; omega
    exact ⟨by simp [hz, hn], by simp [hz, hn], hv⟩
  have hr : (1 : ℚ) ≤ ((I.n * Δ : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hn) h.positive
  refine ⟨?_, ?_, hv⟩
  · linarith [Int.ceil_lt_add_one ((overQ I.A *ᵥ Q.v.val) i - ((I.n * Δ : ℕ) : ℚ))]
  · linarith [Int.lt_floor_add_one ((overQ I.A *ᵥ Q.v.val) i + ((I.n * Δ : ℕ) : ℚ))]

theorem Valid.ordered (h : Q.Valid) : Q.lower ≤ Q.upper := by
  intro i
  exact Int.cast_le (R := ℚ) |>.mp ((h.contains_center i).1.trans (h.contains_center i).2)

theorem Valid.le_rhs (_h : Q.Valid) : Q.upper ≤ I.b :=
  fun _ ↦ min_le_right _ _

theorem Valid.residual (h : Q.Valid) (i : Fin I.m) :
    |(overQ I.A *ᵥ Q.v.val) i - Q.lower i| ≤ ((I.n * Δ : ℕ) : ℚ) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (h.contains_center i).1), sub_le_comm]
  exact Int.le_ceil _

theorem Valid.width (h : Q.Valid) (i : Fin I.m) :
    Q.upper i - Q.lower i ≤ ((2 * I.n * Δ : ℕ) : ℤ) := by
  have hu : (Q.upper i : ℚ) ≤ (overQ I.A *ᵥ Q.v.val) i + ((I.n * Δ : ℕ) : ℚ) :=
    Int.le_floor.mp (min_le_left _ _)
  have he : (Q.upper i : ℚ) - Q.lower i ≤ 2 * ((I.n * Δ : ℕ) : ℚ) := by
    linarith [(abs_le.mp (h.residual i)).2]
  rw [mul_assoc]
  exact_mod_cast he

/-- For integer points this box is exactly the intersection of the original
inequalities with the closed proximity window. -/
theorem allows_iff (Q : Query I Δ) (x : Vec ℤ I.n) :
    (Q.lower ≤ I.A *ᵥ x ∧ I.A *ᵥ x ≤ Q.upper) ↔
    I.A *ᵥ x ≤ I.b ∧
      ∀ i, |(overQ I.A *ᵥ (intVec ℚ x - Q.v.val)) i| ≤ ((I.n * Δ : ℕ) : ℚ) := by
  rw [mulVec_sub, CircuitRows.product]
  simp only [Pi.le_def, lower, upper, Int.ceil_le, le_min_iff, Int.le_floor,
    Pi.sub_apply, intVec, abs_le]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨fun i ↦ (hu i).2,fun i ↦ ⟨by linarith [hl i], by linarith [(hu i).1]⟩⟩
  rintro ⟨hb,hd⟩
  exact ⟨fun i ↦ by linarith [(hd i).1],fun i ↦ ⟨by linarith [(hd i).2], hb i⟩⟩

end GroupOptimization.GeneralDeltaIP.Window.Query
