import GeneralDeltaIP.AstraPricing.DataCode
import GeneralDeltaIP.AstraPricing.MinimumCode

/-! # Computing the price afresh from the original rows and recorded points -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Job

variable {k : ℕ} {Ω : Type} {E : Env Ω} {J : Ω → Job k} {m : Ω → ℕ}
  {X : ∀ i, (J i).Point} {L : ∀ i, List (J i).Point} {A : Ω → Quote k}

def mask (J : Job k) (m : ℕ) (L : List J.Point) : Value :=
  .vec L.length fun j ↦ .bit (decide (J.eligible m (L.get j)))

theorem maskCode (hs : ∀ i, E.oracle i = silent)
    (a : SP E (fun i ↦ (J i).data)) (b : SP E (fun i ↦ .idx (m i)))
    (x : SP E (fun i ↦ (J i).store (L i))) :
    ISP E (fun i ↦ (J i).mask (m i) (L i)) := by
  refine (x.len.integer hs).vec fun F l j ↦ ?_
  have y := (x.pull l).get (i := fun i ↦ i.2) j
  have v := residualCode (E := F) (J := fun i ↦ J i.1) (X := fun i ↦ (L i.1).get i.2) (a.pull l) y
  have d := (b.pull l).castQ.congr fun i ↦
    show Value.rat (m i.1) = .rat ((m i.1 : ℤ) : ℚ) by simp
  let t := fun i : Steps (fun i ↦ (L i).length) ↦ (J i.1).residual ((L i.1).get i.2)
  have test : ISP F (fun i ↦ .vec k fun j ↦ .bit (decide ((m i.1 : ℤ) ∣ t i j))) := by
    refine (v.len.integer (l.silent hs)).vec fun _ g j ↦ ?_
    exact ISP.dividesZ ((g.trans l).silent hs) (d.pull g) ((v.pull g).entry j)
  refine test.share (l.silent hs) fun _ g f ↦ Run.integer ?_ (g.silent (l.silent hs))
  refine (f.len.all (R := fun i j ↦ (m i.1 : ℤ) ∣ t i j) ?_).iff fun _ ↦ Iff.rfl
  exact fun _ r j ↦ (f.pull r).get (i := fun i ↦ i.2) j

theorem policyCode (a : SP E (fun i ↦ (J i).data))
    (x : SP E (fun i ↦ (J i).store (L i))) (f : SP E (fun i ↦ (J i).mask (m i) (L i))) :
    SP E (fun i ↦ ((J i).policy (m i) (L i)).encode) := by
  apply FM.solveCode (S := fun i ↦ (J i).rows (m i) (L i))
  refine x.len.vec fun F l j ↦ ?_
  have y := (x.pull l).get (i := fun i ↦ i.2) j
  have v := residualCode (E := F) (J := fun i ↦ J i.1) (X := fun i ↦ (L i.1).get i.2) (a.pull l) y
  have p := profitCode (E := F) (J := fun i ↦ J i.1) (X := fun i ↦ (L i.1).get i.2) (a.pull l) y
  have z : SP F (fun _ ↦ .integerVector (0 : Vec ℤ k)) := by
    refine v.len.vector fun G _ _ ↦ ?_
    exact Run.literalInt G 0
  have one := Run.literalInt F 1
  refine (((f.pull l).get (i := fun i ↦ i.2) j).ite (v.both (one.both p))
    (z.both (one.both (.literalInt F 0)))).congr fun i ↦ ?_
  rw [rows]
  split <;> rfl

theorem readCode (hs : ∀ i, E.oracle i = silent)
    (a : SP E (fun i ↦ (J i).data)) (p : SP E (fun i ↦ (A i).encode)) :
    ISP E (fun i ↦ .integerVector ((J i).decode (A i))) := by
  have q := radixCode a
  refine (ISP.quotientZ hs p.snd.fst p.snd.snd).share hs fun F l v ↦ ?_
  have hl := l.silent hs
  have top := v.subZ (Run.literalInt F 1)
  refine ((a.fst.pull l).integer hl).vec fun _ t j ↦ ?_
  have ht := t.silent hl
  have power := ((q.pull (t.trans l)).powQ j).congr fun i ↦
    show Value.rat (((J i.1).Q : ℚ)^i.2.val) =
      .rat (((J i.1).Q^i.2.val : ℤ) : ℚ) by simp
  refine (ISP.quotientZ ht (top.pull t) power).share ht fun _ r u ↦ ?_
  have hr := r.silent ht
  have d := ((u.both (q.pull (r.trans (t.trans l)))).integer hr).divMod
    (fun i ↦ (J i.1).posQ)
  refine d.share hr fun _ e h ↦ Run.integer ?_ (e.silent hr)
  have low := (a.snd.snd.snd.fst.pull (t.trans l)).entry j
  exact (((low.pull r).pull e).addQ h.snd).congr fun _ ↦ by simp [decode]

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
