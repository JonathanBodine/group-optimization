import GeneralDeltaIP.AstraHost.Recode

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # The program absorbing one shore -/

namespace Code

open findingSeparation_aux_search

variable {Ω : Type*} {E : Env Ω} {S : Ω → Stage}

theorem count (hk : SP E (fun u ↦ .idx (S u).k)) :
    SP E (fun u ↦ .idx (width (S u).k)) := by
  refine cases3 hk (fun u ↦ (S u).small) ?_
  intro Ω' F f _ k _ e
  exact (Run.const F (width k)).congr fun u ↦ by rw [e u]

theorem next (hc : SP E (fun u ↦ (S u).C.code))
    (hy : SP E (fun u ↦ .mask (S u).Y)) (hk : SP E (fun u ↦ .idx (S u).k))
    (hd : SP E (fun u ↦ (S u).D.code)) :
    SP E (fun u ↦ (S u).next.code) := by
  have A : SP E (fun u ↦ .mat (overQ (S u).C.H)) := hc.fst.snd.fst
  have h := hy.findingSeparation_aux_otherShore
  have x := A.representingSeparation_aux_columnsZ (h.orderedIndices fun _ ↦ rfl)
  have y := A.representingSeparation_aux_columnsZ (hy.orderedIndices fun _ ↦ rfl)
  have l : SP E (fun u ↦ .mat (overQ (S u).D.L)) := hd.snd.snd.snd.snd.snd.fst
  have q : SP E (fun u ↦ .mat (overQ (S u).D.Q)) := hd.snd.snd.snd.snd.snd.snd.fst
  have r : SP E (fun u ↦ .mat (overQ (S u).D.R)) := hd.snd.snd.snd.snd.snd.snd.snd.fst
  have s : SP E (fun u ↦ numbers (S u).D.s) := hd.snd.snd.snd.fst
  have tr := triangle hk (fun u ↦ (S u).small) hd.snd.snd.snd.snd.snd.snd.snd.snd
  have w := count hk
  have t := (l.representingSeparation_aux_columnsZ s).representingSeparation_aux_matrixMulZ tr w
  have g : SP E (fun u ↦ .mat (overQ (S u).A)) := cols
    (r.representingSeparation_aux_matrixMulZ y hy.card)
    (r.representingSeparation_aux_matrixMulZ t w)
  have c := clean g (hy.card.add w)
  have ww : SP E (fun u ↦ .mat (overQ (S u).C.W)) := hc.fst.snd.snd
  have anc := r.representingSeparation_aux_matrixMulZ ww
    (terminals (B := fun u ↦ (S u).C.toBoard) hc.fst)
  have mm : SP E (fun u ↦ .mat (overQ (S u).C.M)) := hc.snd.fst
  have pp : SP E (fun u ↦ .mat (overQ (S u).C.P)) := hc.snd.snd.fst
  have e : SP E (fun u ↦ .idx (S u).C.e) := hc.snd.snd.snd.snd.fst.len
  have hM := rows (cols mm (zeroMatrix mm.len h.card))
    (cols (q.representingSeparation_aux_matrixMulZ pp e)
      (q.representingSeparation_aux_matrixMulZ x h.card))
  have hP := r.representingSeparation_aux_matrixMulZ (cols pp x) (e.add h.card)
  exact (c.fst.both (c.snd.both anc)).both (hM.both (hP.both
    ((pivots hc hy hd).both ((owners hc hy hd).both (tags hc hk hd)))))

theorem absorb (hc : SP E (fun u ↦ (S u).C.code))
    (hy : SP E (fun u ↦ .mask (S u).Y)) (hk : SP E (fun u ↦ .idx (S u).k)) :
    SP E (fun u ↦ .pair (S u).D.code (S u).next.code) := by
  have hd := data (S := fun u ↦ (S u).shore) hc.fst.snd.fst hy hk
  exact hd.both (next hc hy hk hd)

end Code

theorem absorb : Absorb := by
  have a : Binary Stage.src Stage.src := Act.arg _ rfl
  have b : Binary Stage.src (fun S ↦ .pair S.D.code S.next.code) :=
    Binary.map a.fst a.snd fun _ h ↦ Code.absorb (S := id) h.fst h.snd.snd h.snd.fst
  exact bitRun_iff.mpr (Procedure.iff_binary.mpr ⟨_,b,fun S ↦ ⟨_,_,S.good_next,rfl⟩⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Host
