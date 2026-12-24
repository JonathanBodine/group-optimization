import TrimodularIP.SearchCode.Transfer

/-! # Running the three branches following an affordable odd optimum -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Stage

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

variable {Ω : Type} {F : Ω → Stage} {src : Ω → Value}
    {c : ∀ i, Fractions (F i).m} {r : ∀ i, Vec ℤ (F i).n}


namespace Read
variable (h : Read src F)
include h

omit h in
theorem answer {b : Ω → Bool} (hb : Binary src (fun i ↦ .bit (b i)))
    (ok : ∀ i, (F i).X.TrialAnswer (F i).w (F i).t (F i).T (b i)) :
    Procedure src (fun i ↦ (F i).accept) :=
  hb.result fun i ↦ ⟨b i,rfl,ok i⟩

theorem decideTrue (ok : ∀ i, (F i).X.TrialAnswer (F i).w (F i).t (F i).T true) :
    Procedure src (fun i ↦ (F i).accept) :=
  answer (Binary.map h.seed h.point fun D _ ↦ Run.yes D) ok

theorem decideFalse (ok : ∀ i, ¬ ∃ x, (F i).X.Qualifies (F i).w (F i).t x) :
    Procedure src (fun i ↦ (F i).accept) :=
  answer (Binary.map h.seed h.point fun D _ ↦ Run.no D) (fun i ↦ trial_no (ok i))

theorem gap : Binary src (fun i ↦ .rat (gapQ (F i).w (F i).t (F i).v)) :=
  Binary.map h.seed (h.box.snd.snd.snd.pair (h.threshold.pair h.point)) fun _ g ↦
    gapCode g.fst g.snd.fst g.snd.snd

theorem testFull (hr : Binary src (fun i ↦ .integerVector (r i))) :
    Binary src (fun i ↦ .bit (decide ((F i).X.Feasible
      (pointAt (F i).B (liftQ (F i).v) (realVec (r i)))))) :=
  Binary.map h.seed (h.box.pair (h.point.pair (h.basis.pair hr))) fun _ g ↦
    fullCode g.fst g.snd.fst g.snd.snd.fst g.snd.snd.snd (fun i ↦ (F i).data.nonsing)

theorem testSmall (hc : Binary src (fun i ↦ .fractions (c i)))
    (hr : Binary src (fun i ↦ .integerVector (r i))) :
    Binary src (fun i ↦ .bit (decide ((F i).smallGap (c i) (r i)))) := by
  refine Binary.map h.seed (h.gap.pair (h.positions.pair (hc.pair hr))) fun _ g ↦ ?_
  have q := costCode g.snd.fst g.snd.snd.fst g.snd.snd.snd
  refine (smallCode g.fst q).iff fun i ↦ ?_
  rw [gap_val,cost_val]; rfl

theorem small (run : FallbackCode.Priced) (hc : Binary src (fun i ↦ .fractions (c i)))
    (hr : Binary src (fun i ↦ .integerVector (r i)))
    (ho : ∀ i, (F i).Odd (c i) (r i)) (hg : ∀ i, (F i).smallGap (c i) (r i)) :
    Procedure src (fun i ↦ (F i).accept) := by
  let G := fun i ↦ (F i).job (ho i).loose (ho i).two
  let a := fun i ↦ bill (F i).X (c i) _ (scaled_pos (hg i).1)
  have ha : Binary src (fun i ↦ .fractions (a i)) := by
    refine Binary.map h.seed (h.box.pair (h.positions.pair (hc.pair hr))) fun _ g ↦ ?_
    have hd := scaledCode g.snd.fst g.snd.snd.fst g.snd.snd.snd
    exact billCode g.fst g.snd.snd.fst hd fun i ↦ scaled_pos (hg i).1
  exact LooseJob.small (F := G) (a := a) run
    (fun i ↦ (G i).small_bill (ho i).good.1 (ho i).optimal (hg i).1 (hg i).2)
    (h.prepare (fun i ↦ (ho i).loose) (fun i ↦ (ho i).two) ha)

theorem odd (run : FallbackCode.Priced) (fallback : FallbackCode.Fallback)
    (hc : Binary src (fun i ↦ .fractions (c i)))
    (hr : Binary src (fun i ↦ .integerVector (r i)))
    (ho : ∀ i, (F i).Odd (c i) (r i)) :
    Procedure src (fun i ↦ (F i).accept) := by
  apply Procedure.branch (h.testFull hr)
  · exact (h.pull Subtype.val).decideTrue fun i ↦ (ho i.1).positive i.2
  let π := fun i : {i // (F i).fails (r i)} ↦ i.val
  have g := h.pull π
  apply Procedure.branch (g.testSmall (hc.pull π) (hr.pull π))
  · let f := fun i : {i // (F (π i)).smallGap (c (π i)) (r (π i))} ↦ π i.1
    exact (h.pull f).small run (hc.pull f) (hr.pull f) (fun i ↦ ho (f i)) fun i ↦ i.2
  let f := fun i : {i // ¬ (F (π i)).smallGap (c (π i)) (r (π i))} ↦ π i.1
  exact (h.pull f).transfer fallback (hr.pull f)
    (fun i ↦ ho (f i)) (fun i ↦ i.val.property) (fun i ↦ i.2)

end Read
end GroupOptimization.TrimodularIP.UnitBox.Stage
