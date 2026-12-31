import GeneralDeltaIP.FarmTrials.Code
import GeneralDeltaIP.FarmTrials.Coverage
import GeneralDeltaIP.PolynomialHits.Results

/-! # A polynomial list of trials independent of the label tables -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open GroupSFM GroupSFM.Machine TrimodularIP.Margin Farm.Trials

theorem farmTrials : FarmTrials := by
  intro g Ω src n s B F seed data radius ok lim
  rw [bitData_iff] at seed data radius
  obtain ⟨t,hit⟩ := PolyHit.polynomialHits g 3
  let k := fun i ↦ B i + 1
  let m := fun i ↦ count (n i) (k i) t
  have r : Binary src (fun i ↦ .idx (k i)) :=
    Binary.map seed radius fun E h ↦ h.add (Run.one E)
  have size : Binary src (fun i ↦ .idx (m i)) :=
    Binary.map seed (data.fst.pair r) fun _ h ↦ countCode t h.fst h.snd
  let key := Binary.arg (fun i : Steps m ↦ src i.1) (fun i ↦ .idx i.2.val)
  obtain ⟨y,code,win⟩ := solveOne (t := t) (F := fun i : Steps m ↦ F i.1)
    (k := fun i ↦ k i.1) (j := fun i ↦ i.2)
    (key.fst.seq (seed.pull Sigma.fst)) (key.fst.seq (data.pull Sigma.fst))
    (key.fst.seq (r.pull Sigma.fst)) key.snd (fun i ↦ ok i.1)
  refine ⟨m,fun i j ↦ y ⟨i,j⟩,bitData_iff.mpr (Binary.tab size code),fun i ↦ ?_⟩
  exact coverage hit (ok i) (lim i) (fun j ↦ win ⟨i,j⟩)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
