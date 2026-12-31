import GeneralDeltaIP.StarMachine.Iteration
import GeneralDeltaIP.StarSweep.Results
import GeneralDeltaIP.StarSequence.Results

/-! # Computing the whole family of local signed matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Finset Matrix Module Binary Function Cap Saturation
open StarRepair Subdivision Relations Replication
open scoped Classical

open GroupSFM GroupSFM.Machine Gain.Reading

variable {Ω : Type} {E : Env Ω} {N m r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    {a z : ∀ i, Fin (N i) → Fin (m i)} {v : ∀ i, Fin (m i)}
    {B T : ∀ i, Finset (Fin (m i))} {e : ∀ i, Fin (N i)}

theorem chartCode (src : SP E (fun i ↦ pack (H i) (a i) (z i)))
    (mask : SP E (fun i ↦ .mask (T i))) (all : SP E (fun i ↦ .mask (B i))) :
    SP E (fun i ↦ makeChart (StarCode.row (H i) (a i) (z i) (T i) (B i))) := by
  have cols := domainCode src mask
  refine src.fst.vec fun _ l v ↦ ?_
  have source := trialCode (src.snd.fst.pull l) (cols.pull l) (starCode (src.pull l) v)
  refine source.len.vector fun F k e ↦ ?_
  have blank := ((all.pull l).mem v).pull k
  refine (blank.ite (Run.zeroQ F) ((source.pull k).entry e)).congr fun i ↦ ?_
  by_cases h : i.1.2 ∈ B i.1.1 <;> simp [StarCode.row,h]

theorem buildCharts : BuildCharts := by
  intro c h Ω E N m r H a z src
  obtain ⟨all,each⟩ := sequenceCode src c h
  exact ⟨all,fun j ↦ ⟨each j,chartCode src (each j) all⟩⟩

theorem charts_ok : Charts := charts_of sweep_ok

end GroupOptimization.GeneralDeltaIP.StarCode
