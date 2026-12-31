import GeneralDeltaIP.PanelChart.Build
import GeneralDeltaIP.ReadingBuildCode.Results
import GeneralDeltaIP.Complement.Results

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Matrix PortMap GroupSFM GroupSFM.Machine Gain
open scoped Classical

namespace PanelProof

variable {Ω : Type} {E : Env Ω} {a b : Ω → ℕ}

theorem transCode {B : ∀ i, Matrix (Fin (a i)) (Fin (b i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (B i))) (size : SP E (fun i ↦ .idx (b i))) :
    SP E (fun i ↦ .integerMatrix (B i)ᵀ) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  exact mat.transposed size

theorem residualCode {B : ∀ i, Matrix (Fin (a i)) (Fin (a i)) ℤ}
    (data : SP E (fun i ↦ .integerMatrix (B i))) :
    SP E (fun i ↦ .integerMatrix (1 - B i)) := by
  have mat : SP E (fun i ↦ .mat (overQ (B i))) := data
  have one := mat.len.identityMatrix
  have diff : SP E (fun i ↦ .mat (1 - overQ (B i))) := by
    refine mat.len.vec fun _ l j ↦ (mat.len.pull l).vector fun _ t k ↦ ?_
    exact ((((one.pull l).line j).pull t).entry k).subQ
      ((((mat.pull l).line j).pull t).entry k)
  change SP E (fun i ↦ .mat (overQ (1 - B i)))
  refine diff.congr fun i ↦ congrArg Value.mat ?_
  unfold overQ
  rw [Matrix.map_sub, Matrix.map_one _ (map_zero _) (map_one _)]
  exact map_sub _

theorem compile {n t f : Ω → ℕ}
    {F : ∀ i, PortMap.Panel (n i) (n i*3) (f i)}
    {A : ∀ i, Matrix (Fin (n i*3)) (Fin (t i)) ℤ}
    (size : SP E (fun i ↦ .idx (n i))) (data : SP E (fun i ↦ (F i).encode))
    (out : SP E (fun i ↦ (F i).result (A i))) (ok : ∀ i, OrientedPanel (F i) (A i)) :
    SP E (fun i ↦ (panelChart (F i) (A i) (reader (ok i))).input) := by
  have N : SP E (fun i ↦ .idx (n i * 3)) := data.fst
  have M : SP E (fun i ↦ .integerMatrix (F i).M) := data.snd.fst
  have X : SP E (fun i ↦ .integerMatrix (F i).X) := data.snd.snd.fst
  have Y : SP E (fun i ↦ .integerMatrix (F i).Y) := data.snd.snd.snd
  have P : SP E (fun i ↦ .integerMatrix ((F i).back (A i))) := out.snd.snd
  have atCode : SP E (fun i ↦ .integerMatrix (A i)ᵀ) := out.fst
  have a : SP E (fun i ↦ .integerMatrix (A i)) := by
    simpa only [transpose_transpose] using transCode atCode N
  have build := Reading.buildCode (A := A) atCode.len a
    (fun i r ↦ (Reading.build_sound (ok i).2.1 r).small)
  have re := reviseCode size N (Gain.Complement.concat Y M) X
  have C : SP E (fun i ↦ .integerMatrix (heights (F i) (A i))) :=
    prodCode build (transCode re N) size
  have inv := liftCode size M (fun i ↦ full (ok i))
  have shift := residualCode (prodCode (transCode P size) C size)
  have D := prodCode (transCode inv M.len) shift size
  exact (transCode (Gain.Complement.concat P M) size).both (Gain.Complement.concat C D)

end PanelProof

theorem panelChartCode : PanelChartCode := by
  intro Ω E n t f F A size data out ok
  exact ⟨_,PanelProof.compile size data out ok,fun i ↦ PanelProof.valid (ok i)⟩

end GroupOptimization.GeneralDeltaIP.Terminals
