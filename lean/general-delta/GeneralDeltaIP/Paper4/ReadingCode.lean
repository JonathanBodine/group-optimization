import GeneralDeltaIP.Paper4.Alternatives
import GeneralDeltaIP.PortTabulate.Results

/-! # Binary computation of the quotient coordinates and signed charts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4.Center

open PortChart Binary BinaryCode
open Pruning (Tree)
open DisplayTree (Model)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

namespace Tables

def raw {e : ℕ} (F : Tables e) := Value.pair (.idx e) (.pair (matrix F.Q) (matrix F.P))

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {e : Ω → ℕ}
    {F : ∀ i, Tables (e i)} {x : ∀ i, Fin (e i) → Bin}

private theorem pivotsCode (data : SP E (fun i ↦ (F i).raw)) :
    SP E (fun i ↦ .vec (F i).d fun j ↦ .idx (order (extra (F i).Q (F i).P) j).val) := by
  have tab := tableCode data.fst data.snd.fst
  have code : SP E (fun i ↦ matrix (extra (F i).Q (F i).P)) := by
    refine data.snd.snd.len.vec fun _ l j ↦ ?_
    exact residualCode (tab.pull l) ((data.snd.snd.pull l).get (i := fun i ↦ i.2) j)
  exact (basisCode data.fst code).2.1

private theorem coordinateCode (l : ℕ) (data : SP E (fun i ↦ (F i).raw))
    (v : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ .bit (decide ((F i).coordinate l (x i) ≠ 0))) := by
  have ids := pivotsCode (F := F) data
  have r := residualCode (tableCode data.fst data.snd.fst) v
  refine (ids.len.any (R := fun i j ↦ j.val = l ∧ BinaryCode.residual (table (F i).Q)
    (x i) (order (extra (F i).Q (F i).P) j) ≠ 0) ?_).iff fun i ↦ ?_
  · intro G h j
    have pos := (ids.pull h).get (i := fun i ↦ i.2) j
    exact (j.eq (Run.const G l)).conj ((r.pull h).get
      (i := fun i ↦ order (extra (F i.1).Q (F i.1).P) i.2) pos)
  constructor
  · rintro ⟨j,rfl,h⟩
    have hj : j.val < (F i).d := j.isLt
    simpa [coordinate,hj] using h
  by_cases hl : l < (F i).d
  · exact fun h ↦ ⟨⟨l,hl⟩,rfl,by simpa [coordinate,hl] using h⟩
  simp [coordinate,hl]

theorem readingCode (j : Fin 3) (data : SP E (fun i ↦ (F i).raw))
    (v : SP E (fun i ↦ vector (x i))) :
    SP E (fun i ↦ .bit (decide ((F i).reading (x i) j ≠ 0))) := by
  have a := coordinateCode (F := F) 0 data v
  have b := coordinateCode (F := F) 1 data v
  have two := (pivotsCode (F := F) data).len.eq (Run.const E 2)
  fin_cases j
  · exact a
  · exact b
  have sum := (a.conj b.neg).disj (a.neg.conj b)
  refine (two.conj sum).iff fun i ↦ ?_
  by_cases h : (F i).d = 2
  · simp only [reading,LinearMap.pi_apply,h,true_and]
    exact (by decide : ∀ a b : Bin, (a ≠ 0 ∧ ¬ b ≠ 0 ∨ ¬ a ≠ 0 ∧ b ≠ 0) ↔ a+b ≠ 0)
      ((F i).coordinate 0 (x i)) ((F i).coordinate 1 (x i))
  simp [reading,h]

theorem wingCode (seed : Binary src (fun _ ↦ Seed.seed true))
    (data : Binary src (fun i ↦ (F i).raw)) :
    Binary src (fun i ↦ (F i).wing.encode) := by
  have width : Binary src (fun i ↦ .idx (F i).d) :=
    Binary.map seed data fun _ t ↦ (pivotsCode (F := F) t).len
  have chart : Binary src (fun i ↦ PortChart.encoded (F i).base) :=
    Binary.map seed data fun _ t ↦ tabulate t.fst t.snd.fst t.snd.snd
  exact width.pair (bitData_iff.mp (signCode (A := fun i ↦ (F i).base)
    (bitData_iff.mpr seed) (bitData_iff.mpr data.fst) (bitData_iff.mpr chart)))

end Tables

end GroupOptimization.GeneralDeltaIP.Paper.S4.Center
