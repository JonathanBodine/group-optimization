import GeneralDeltaIP.AstraHost.Append

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Reassignment of columns and pivots -/

namespace Code

open findingSeparation_aux_search

variable {Ω : Type*} {E : Env Ω} {S : Ω → Stage}

theorem pivots (hc : SP E (fun u ↦ (S u).C.code))
    (hy : SP E (fun u ↦ .mask (S u).Y)) (hd : SP E (fun u ↦ (S u).D.code)) :
    SP E (fun u ↦ numbers (S u).pivot) := by
  have j : SP E (fun u ↦ numbers ((S u).Yᶜ.orderEmbOfFin rfl)) :=
    hy.findingSeparation_aux_otherShore.orderedIndices (fun _ ↦ rfl)
  have h := find (z := fun u ↦ (S u).loc) j hd.fst
    (fun u ↦ ((S u).Yᶜ.orderEmbOfFin rfl).injective) (fun u ↦ (S u).locate)
  have a : SP E (fun u ↦ numbers ((S u).first ∘ (S u).C.I)) := hc.snd.snd.snd.fst
  have b : SP E (fun u ↦ numbers ((S u).fresh ∘ (S u).loc)) := by
    refine h.len.vec fun _ l i ↦ ?_
    exact (hc.snd.snd.snd.snd.fst.len.pull l).add ((h.pull l).indexAt i)
  exact appendIndex a b

theorem stays {i : ∀ u, Fin (S u).C.t} (hc : SP E (fun u ↦ (S u).C.code))
    (hd : SP E (fun u ↦ (S u).D.code)) (hi : SP E (fun u ↦ .idx (i u).val)) :
    SP E (fun u ↦ .bit (decide ((S u).keep (i u)))) := by
  have q : SP E (fun u ↦ .mat (overQ (S u).D.Q)) := hd.snd.snd.snd.snd.snd.snd.fst
  have w : SP E (fun u ↦ .mat (overQ ((S u).C.T (i u)))) := hc.snd.snd.snd.snd.snd.get hi
  exact (zeroTest (q.representingSeparation_aux_matrixMulZ w (Run.const E 3))
    (Run.const E 3)).iff fun _ ↦ Iff.rfl

theorem owners (hc : SP E (fun u ↦ (S u).C.code))
    (hy : SP E (fun u ↦ .mask (S u).Y)) (hd : SP E (fun u ↦ (S u).D.code)) :
    SP E (fun u ↦ numbers (S u).owner) := by
  have st : SP E (fun u ↦ .idx (S u).star.val) := hc.snd.snd.snd.snd.snd.len
  have o : SP E (fun u ↦ numbers (S u).C.owner) := hc.snd.snd.snd.snd.fst
  have a : SP E (fun u ↦ numbers ((S u).label ∘ (S u).C.owner)) := by
    refine o.len.vec fun _ l i ↦ ?_
    have h := (o.pull l).indexAt i
    have b := stays (S := S ∘ Sigma.fst) (i := fun t ↦ (S t.1).C.owner t.2)
      (hc.pull l) (hd.pull l) h
    refine (b.ite h (st.pull l)).congr fun t ↦ ?_
    simp only [Function.comp_apply,Stage.label]
    split <;> rfl
  have b : SP E (fun u ↦ numbers (fun _ : Fin (S u).Yᶜ.card ↦ (S u).star)) :=
    hy.findingSeparation_aux_otherShore.card.vec fun _ l _ ↦ st.pull l
  exact appendIndex a b

theorem tags (hc : SP E (fun u ↦ (S u).C.code))
    (hk : SP E (fun u ↦ .idx (S u).k)) (hd : SP E (fun u ↦ (S u).D.code)) :
    SP E (fun u ↦ .vec ((S u).C.t+1) (fun i ↦ tab ((S u).T i))) := by
  have r : SP E (fun u ↦ .mat (overQ (S u).D.R)) := hd.snd.snd.snd.snd.snd.snd.snd.fst
  have s : SP E (fun u ↦ numbers (S u).D.s) := hd.snd.snd.snd.fst
  have a : SP E (fun u ↦ .vec (S u).C.t (fun i ↦ tab ((S u).tag i))) := by
    refine hc.snd.snd.snd.snd.snd.len.vec fun D l i ↦ ?_
    have b := stays (S := S ∘ Sigma.fst) (i := Sigma.snd) (hc.pull l) (hd.pull l) i
    have t : SP D (fun u ↦ .mat (overQ ((S u.1).C.T u.2))) :=
      (hc.snd.snd.snd.snd.snd.pull l).get i
    have h := (r.pull l).representingSeparation_aux_matrixMulZ t (Run.const D 3)
    have z := zeroMatrix (r.len.pull l) (Run.const D 3)
    refine (b.ite h z).congr fun t ↦ ?_
    simp only [Function.comp_apply,Stage.tag]
    split <;> rfl
  have tri := marker hk (fun u ↦ (S u).small) hd.snd.snd.snd.snd.snd.snd.snd.snd
  have g : SP E (fun u ↦ .mat (overQ (S u).merged)) :=
    (r.len.representingSeparation_aux_identityZ.representingSeparation_aux_columnsZ s
      ).representingSeparation_aux_matrixMulZ tri (Run.const E 3)
  have h : SP E (fun u ↦ .vec 1 (fun _ ↦ tab (S u).merged)) :=
    (Run.const E 1).vec fun _ l _ ↦ g.pull l
  refine (a.appendArray h).congr fun u ↦ congrArg (Value.vec _) ?_
  ext i
  induction i using Fin.addCases <;> simp [Stage.T]

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
