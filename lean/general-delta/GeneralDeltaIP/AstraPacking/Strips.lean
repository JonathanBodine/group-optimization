import GeneralDeltaIP.AstraPacking.Cycle
import GeneralDeltaIP.AstraPacking.PosetPins
import GeneralDeltaIP.HeightSeparation.Results
import GeneralDeltaIP.CutHeight.Metric

/-! # Weighted upsets with simultaneous realizability on separated height intervals -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
open Finset Packing
open scoped Classical

variable {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
  [Fintype G] [Fintype R] {f : V → G} {S : Set G} {H : AddSubgroup G}
  {X : R → Finset V} {w u : R → ℝ} {h : V → ℝ} {q L : ℕ}

def Up (U : Finset V) : Prop := ∀ x ∈ U, ∀ y, x ≤ y → y ∈ U

structure Clip (h : V → ℝ) (a b : ℝ) (U : Finset V) : Prop where
  up : Up U
  lower : ∀ x ∈ U, a ≤ h x
  upper : ∀ x ∉ U, h x ≤ b

def Separate {E : Type} (a b : E → ℝ) (L : ℕ) :=
  Pairwise (fun i j ↦ b i + 2*L < a j ∨ b j + 2*L < a i)

def value (f : V → G) (U : Finset V) := ∑ x ∈ U, f x

def Feasible (f : V → G) (h : V → ℝ) (S : Set G) (q L : ℕ) :=
  ∀ {E : Type} [Fintype E], Fintype.card E ≤ q →
    ∀ (a b : E → ℝ) (U : E → Finset V), (∀ i, Clip h (a i) (b i) (U i)) →
    Separate a b L → ∑ i, value f (U i) ∈ S

def Adjusted (w u : R → ℝ) := ∀ i, w i / 2 ≤ u i ∧ u i ≤ w i

def StripBound : Prop :=
  ∀ q L : ℕ, ∃ b : ℕ,
    ∀ {V G R : Type} [AddCommGroup G] [PartialOrder V] [Fintype V] [DecidableEq V]
      [Fintype G] [Fintype R], Fintype.card G ≤ q →
      ∀ (S : Set G) (H : AddSubgroup G), ContainsGroups S H →
      ∀ (f : V → G) (X : R → Finset V) (w : R → ℝ), (∀ i, Up (X i)) →
        (∀ i, value f (X i) ∉ H) → (∀ i, 0 ≤ w i) →
        (∀ u, Adjusted w u → Feasible f (cutHeight X u) S q L) →
        ∑ i, w i ≤ (b : ℝ)

omit [Fintype V] in
theorem ordered (up : ∀ i, Up (X i)) (nn : ∀ i, 0 ≤ w i) (box : Adjusted w u)
    {x y : V} (le : x ≤ y) :
    cutHeight X u x ≤ cutHeight X u y ∧
      cutDistance X w x y ≤ 2 * |cutHeight X u x - cutHeight X u y| := by
  have mono : cutHeight X u x ≤ cutHeight X u y := by
    apply sum_le_sum
    intro i _
    have hu : 0 ≤ u i := by linarith [nn i, box i]
    by_cases hx : x ∈ X i
    · simp [hx,up i x hx y le]
    simp only [ite_eq_right hx]
    split <;> simp [hu]
  refine ⟨mono, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr mono), cutHeight, cutHeight,
    ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hx : x ∈ X i
  · simp [hx,up i x hx y le]
  by_cases hy : y ∈ X i <;> simp [hx,hy]
  linarith [box i]

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word.Strips
