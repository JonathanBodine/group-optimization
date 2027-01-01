import GeneralDeltaIP.AstraPacking.Path

/-! # Low changes place the center bit within load distance of a clipping -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
open Finset Packing Strips
open scoped Classical

variable {V G R I : Type} [AddCommGroup G] [Fintype R] [DecidableEq R] [DecidableEq V]
  [Fintype I] {A B : Finset R} {U : Finset (Finset R)} {a : R → G} {P : Page G}
  {t : Transfer}

variable {w u : R → ℝ} {L : ℕ} {α β : ℝ}

def height (u : R → ℝ) := cutHeight (test (R := R)) u

theorem bound_gap (nn : ∀ i, 0 ≤ w i) (weights : Adjusted w u)
    (load : (∑ i, if i ∈ B ∧ i ∉ A then w i else 0) ≤ (L : ℝ)) :
    height u B - height u A ≤ L := by
  unfold height cutHeight
  rw [← sum_sub_distrib]
  refine (sum_le_sum ?_).trans load
  intro i _
  have hi := weights i
  have nz := nn i
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [a,b] <;> linarith

theorem radius (clip : Clip (height u) α β U)
    (nn : ∀ i, 0 ≤ w i) (weights : Adjusted w u)
    (load₁ : t ∉ P.high → (∑ i, if i ∈ B ∧ i ∉ A then w i else 0) ≤ (L : ℝ))
    (load₂ : -t ∉ P.high → (∑ i, if i ∈ A ∧ i ∉ B then w i else 0) ≤ (L : ℝ))
    (used : (bit U B - bit U A) • t ∉ P.high) :
    α - L ≤ height u A ∧ height u A ≤ β + L := by
  have pos := Nat.cast_nonneg (α := ℝ) L
  by_cases b : B ∈ U <;> by_cases a : A ∈ U
  · simp [bit,b,a,P.free] at used
  · have low : t ∉ P.high := by simpa [bit,b,a] using used
    have gap := bound_gap nn weights (load₁ low)
    constructor <;> linarith [clip.lower _ b,clip.upper _ a]
  · have low : -t ∉ P.high := by simpa [bit,b,a] using used
    have gap := bound_gap nn weights (load₂ low)
    constructor <;> linarith [clip.lower _ a,clip.upper _ b]
  · simp [bit,b,a,P.free] at used

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Patterns
