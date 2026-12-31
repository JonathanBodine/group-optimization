import GeneralDeltaIP.TableReduction.Restore
import GeneralDeltaIP.Localization.Classes

/-! # Low loads and the weight lost at reserved indices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.QuotientTable

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open Localize

variable {I G : Type} [AddCommGroup G] [Fintype G] [Fintype I] {a m J : ℕ}
variable {P : Devices I a G} (F : Reduction P m J)
  {d : StarRefinement.Display a} {H : Type} [Fintype H] {L : ℕ}

def Keep (z : Fin a → ℤ) : Prop := ∀ i ∈ F.R, P.read z i ∈ (F.motion i).space

theorem low_total (z : H → Fin a → ℤ) (τ : H → I → Tag G) (w : H → ℝ)
    (ok : ∀ h, P.Accept d (z h) (τ h)) (small : ∀ h i, Tiny (P.read (z h) i))
    (nn : ∀ h, 0 ≤ w h)
    (low : ∀ i t, Root t → ¬ (P.arm i).High m t →
      (∑ h, if P.read (z h) i = t then w h else 0) ≤ (L : ℝ)) (i) :
    (∑ h, if P.read (z h) i ∈ (F.motion i).space then 0 else w h) ≤
      ((roots.card * L : ℕ) : ℝ) := by
  let f h t := if P.read (z h) i = t ∧ t ∉ (F.motion i).space then w h else 0
  calc
    _ ≤ ∑ h, ∑ t ∈ roots, f h t := by
      apply sum_le_sum
      intro h _
      have nonneg (t) (_ : t ∈ roots) : 0 ≤ f h t := by
        unfold f
        split <;> simp [nn]
      split
      next _ => exact sum_nonneg nonneg
      next off =>
        obtain ⟨u,hu,tr,_⟩ := (ok h).2 i
        have root : Root (P.read (z h) i) := by
          refine ⟨small h i, ?_, fun e ↦ off (e.symm ▸ (F.motion i).space.zero_mem)⟩
          rw [← tr]
          exact (P.arm i).balance u hu.ker
        simpa [f, off] using
          (single_le_sum nonneg (mem_roots.mpr root))
    _ ≤ ∑ _t ∈ roots, (L : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro t ht
      by_cases mem : t ∈ (F.motion i).space
      · simp [f, mem]
      · have root := mem_roots.mp ht
        simpa [f, mem] using low i t root (mt ((F.motion i).capture t root) mem)
    _ = _ := by simp

theorem missed (z : H → Fin a → ℤ) (w : H → ℝ) (nn : ∀ h, 0 ≤ w h)
    (low : ∀ i, (∑ h, if P.read (z h) i ∈ (F.motion i).space then 0 else w h) ≤ (L : ℝ)) :
    (∑ h ∈ univ.filter (fun h ↦ ¬ Keep F (z h)), w h) ≤ ((F.R.card * L : ℕ) : ℝ) := by
  let f i h := if P.read (z h) i ∈ (F.motion i).space then (0 : ℝ) else w h
  rw [sum_filter]
  calc
    _ ≤ ∑ h, ∑ i ∈ F.R, f i h := by
      apply sum_le_sum
      intro h _
      have nonneg (i) (_ : i ∈ F.R) : 0 ≤ f i h := by unfold f; split <;> simp [nn]
      split
      next fail =>
        unfold Keep at fail
        push Not at fail
        obtain ⟨i,hi,off⟩ := fail
        simpa [f,off] using single_le_sum nonneg hi
      next _ => exact sum_nonneg nonneg
    _ ≤ ∑ _i ∈ F.R, (L : ℝ) := by rw [sum_comm]; exact sum_le_sum fun i _ ↦ low i
    _ = _ := by simp

end GroupOptimization.GeneralDeltaIP.Packing.QuotientTable
