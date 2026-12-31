import GeneralDeltaChallenges.GraphParity
import TrimodularIP.Program

/-! # Computing the parity matrix by charged integer division -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.GraphGuide

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

theorem residueAct {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    (seed : Act E (fun _ ↦ Seed.seed true)) (mat : Act E (fun i ↦ .integerMatrix (A i))) :
    Act E (fun i ↦ .integerMatrix (residue (A i))) := by
  refine computeAct seed mat fun D hs data ↦ ?_
  refine (data.len.integer hs).vec fun F l he ↦ ?_
  have row := (data.pull l).line he
  refine (row.len.integer (l.silent hs)).vec fun G t hj ↦ ?_
  have entry : SP G (fun i ↦ .rat (A i.1.1 i.1.2 i.2)) := (row.pull t).entry hj
  have ht := (t.trans l).silent hs
  have div := ((entry.both (Run.literalInt G 2)).integer ht).divMod (fun _ ↦ by decide)
  exact div.share ht fun _ w z ↦ z.snd.integer (w.silent ht)

end GroupOptimization.GeneralDeltaIP.GraphGuide
