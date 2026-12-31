import GeneralDeltaIP.CutReduction.Test

/-! # Reducing corner packing to cut packing

Every pair in a low scope is separated only by cuts with low trace.
Singleton price scopes have distance zero. Thus the cut packing
estimate applies with the original parameters and unchanged weights.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Corner CutReduction
open scoped Classical

private theorem distances {V I G H : Type} [DecidableEq V] [Fintype V]
    [AddCommGroup G] [Fintype H] {L : ℕ} {T : I → TransferTable G}
    {c : I → Fin 3 → V} {S : H → Finset V} {w : H → ℝ}
    (nn : ∀ h, 0 ≤ w h)
    (load : ∀ i, (∑ h, if trace (c i) (S h) ∈ (T i).high then 0 else w h) ≤ (L : ℝ)) :
    (system T c).Local S w L := by
  rintro (i|⟨i, j⟩) x hx y hy
  · change x ∈ low (T i) (c i) at hx
    change y ∈ low (T i) (c i) at hy
    refine (sum_le_sum fun h _ ↦ ?_).trans (load i)
    by_cases same : x ∈ S h ↔ y ∈ S h
    · rw [ite_eq_left same]
      split
      · exact le_rfl
      exact nn h
    have active : Changes (low (T i) (c i)) (S h) := by
      by_cases hit : x ∈ S h
      · exact ⟨x, hx, y, hy, hit, fun mem ↦ same (iff_of_true hit mem)⟩
      exact ⟨y, hy, x, hx, by_contra fun miss ↦ same (iff_of_false hit miss), hit⟩
    rw [ite_eq_right same, ite_eq_right (low_of_changes active)]
  · have eq : x = y := (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    simp [eq, cutDistance]

theorem cutReduction : CutReduction := by
  intro packing q L
  obtain ⟨b, bound⟩ := packing q L
  refine ⟨b, ?_⟩
  intro G V I _ _ _ _ _ size T c rule H _ S a w ok nz nn load
  have cuts (h) := effective (T := T) (c := c) (X := S h) (a := a h) (ok h) (nz h)
  exact bound size (system T c) (test rule) S w (fun h ↦ (cuts h).1)
    (fun h ↦ (cuts h).2) nn (distances nn load)

end GroupOptimization.GeneralDeltaIP.Packing
