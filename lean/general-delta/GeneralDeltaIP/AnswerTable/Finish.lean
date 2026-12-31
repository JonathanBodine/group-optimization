import GeneralDeltaChallenges.StableAnswer
import GeneralDeltaIP.PerturbWeights.Results

/-! # Capturing a perturbed optimum suffices for the original objective -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset GroupSFM GroupSFM.Machine
open scoped Classical

variable {n : ℕ} {G : Graph (Fin n)} {A Y : Finset (Fin n)} {L : Labelling.{0} n}

/-- A feasible competitor witnesses nonemptiness of the finite search domain.
Maximizing the perturbed profit there cannot decrease original profit. -/
private theorem best_tilt (w : Fin n → ℤ) (hy : accepts G A L Y) :
    ∃ S, accepts G A L S ∧ wins G A (tilt w) L.γ S ∧
      (∑ i ∈ Y, w i) ≤ ∑ i ∈ S, w i := by
  let B := A.powerset.filter (accepts G A L)
  have mem (T) : T ∈ B ↔ accepts G A L T := by
    unfold B
    rw [mem_filter, mem_powerset]
    exact ⟨And.right, fun h ↦ ⟨h.1,h⟩⟩
  have ne : B.Nonempty := ⟨Y, (mem _).mpr hy⟩
  obtain ⟨S, hs, opt⟩ := exists_max_image B (fun T ↦ ∑ i ∈ T, tilt w i) ne
  have ok := (mem S).mp hs
  refine ⟨S, ok, ⟨ok.1, ok.2.1, ?_⟩, ?_⟩
  · intro T sub ind eq
    exact opt T ((mem T).mpr ⟨sub, ind, eq.trans ok.2.2⟩)
  · exact le_of_not_gt fun gt ↦ (opt Y ((mem _).mpr hy)).not_gt ((perturbWeights w S Y).2 gt)

theorem finish : Finish := by
  intro n m g G A L w a b size finds reply
  refine ⟨reply.1, ?_⟩
  intro Y hy
  obtain ⟨S, ok, best, le⟩ := best_tilt w hy
  have card : Fintype.card L.G ≤ g := by
    rw [Fintype.card_congr L.e.symm, Fintype.card_fin]
    exact size
  have win := reply.2 S ok (finds L.γ S card best)
  exact ⟨win.1, le.trans win.2⟩

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
