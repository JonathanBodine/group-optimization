import GeneralDeltaChallenges.PortMake
import GeneralDeltaIP.BinaryAlgebra.Results

/-! # Computing the private basis and the two padded residual rows -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open GroupSFM GroupSFM.Machine BinaryCode

private theorem axis_bit {p n : ℕ} (B : Data p n) (k : ℕ) (j : Fin n) :
    (∃ i : Fin p, i.val = k ∧ B i j ≠ 0) ↔ axis B k j ≠ 0 := by
  constructor
  · rintro ⟨i,rfl,h⟩
    simpa [axis] using h
  unfold axis
  split
  · exact fun h ↦ ⟨_,rfl,h⟩
  simp

private theorem axisCode {Ω : Type} {E : Env Ω} {p n : Ω → ℕ}
    {B : ∀ i, Data (p i) (n i)} (k : ℕ)
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ matrix (B i))) :
    SP E (fun i ↦ vector (axis (B i) k)) := by
  refine size.vec fun _ l j ↦ ?_
  refine ((data.len.pull l).any (R := fun i u ↦ u.val = k ∧ B i.1 u i.2 ≠ 0)
    ?_).iff fun i ↦ axis_bit (B i.1) k i.2
  intro F m u
  have row := (data.pull (m.trans l)).get (i := fun i ↦ i.2) u
  exact (u.eq (Run.const F k)).conj (row.get (i := fun i ↦ i.1.2) (j.pull m))

theorem tabulate : Tabulate := by
  intro Ω E q p n A B size left right
  have tab := tableCode size left
  have data : SP E (fun i ↦ matrix (extra (A i) (B i))) := by
    refine right.len.vec fun _ l j ↦ ?_
    exact residualCode (tab.pull l) ((right.pull l).get (i := fun i ↦ i.2) j)
  have rows := (basisCode size data).2.2
  exact (basisCode size left).2.2.both
    ((axisCode 0 size rows).both (axisCode 1 size rows))

end GroupOptimization.GeneralDeltaIP.PortChart
