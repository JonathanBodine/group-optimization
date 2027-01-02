import TrimodularIP.SearchCode.Odd

/-! # The all-tight case and affordable labels in the loose denominator-two case -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Stage

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical


variable (I : Stage)

def affordable (c : Fractions I.m) (o : Option (Vec ℤ I.n)) :=
  UnderGap I.D (I.prices c) I.w I.t o

def best (c : Fractions I.m) (H : Vec ℤ I.n) (o : Option (Vec ℤ I.n)) :=
  (I.X.vertexLabel (liftQ I.v) I.D I.z H I.p).Answer (I.prices c) o

theorem yes_iff {c : Fractions I.m} {o : Option (Vec ℤ I.n)}
    {H : Vec ℤ I.n} (ht : ChartTest I.B (liftQ I.v) I.z I.p H)
    (hb : I.Good c) (ho : I.best c H o) (hl : ¬ I.loose) :
    I.X.TrialAnswer I.w I.t I.T (decide (I.affordable c o)) := by
  have e := all_tight (t := I.t) I.vertex.1 hb.1 I.data.coordinates ht hl ho
  exact ⟨fun hx ↦ decide_eq_true (e.mpr hx),fun _ _ _ h ↦ e.mp (of_decide_eq_true h)⟩

theorem odd_of_affordable {c : Fractions I.m} {o : Option (Vec ℤ I.n)}
    (hl : I.loose) (hp : I.p = 2) (hb : I.Good c)
    (ho : I.best c (I.H hl) o) (hg : I.affordable c o) : I.Odd c (o.getD 0) := by
  cases o with
  | none => exact (False.elim hg)
  | some y =>
    refine ⟨hl,hp,hb,?_,hg⟩
    unfold best at ho
    rw [hp] at ho
    exact ho

theorem no_qualified {c : Fractions I.m} {o : Option (Vec ℤ I.n)}
    (hl : I.loose) (hb : I.Good c) (ho : I.best c (I.H hl) o)
    (hg : ¬ I.affordable c o) : ¬∃ x, I.X.Qualifies I.w I.t x := by
  rintro ⟨x,hx⟩
  exact hg (underGap_of_qualified I.vertex.1 hb.1 I.data.coordinates (I.job hl rfl).test ho hx)

variable {Ω : Type} {F : Ω → Stage} {src : Ω → Value}
    {c : ∀ i, Fractions (F i).m} {H : ∀ i, Vec ℤ (F i).n}

    {o : ∀ i, Option (Vec ℤ (F i).n)}

namespace Read
variable (h : Read src F)
include h

theorem optimize (hc : Binary src (fun i ↦ .fractions (c i)))
    (hh : Binary src (fun i ↦ .integerVector (H i))) :
    ∃ o : ∀ i, Option (Vec ℤ (F i).n), Binary src (fun i ↦ Label.packed (o i)) ∧
      ∀ i, (F i).best (c i) (H i) (o i) :=
  Chart.optimize h.seed h.box h.positions h.origin hh h.prime hc
    (fun i ↦ (F i).data.prime) (fun i ↦ (F i).data.tu)

theorem affordableCode (hc : Binary src (fun i ↦ .fractions (c i)))
    (ho : Binary src (fun i ↦ Label.packed (o i))) :
    Binary src (fun i ↦ .bit (decide ((F i).affordable (c i) (o i)))) :=
  Binary.map h.seed (h.gap.pair (h.positions.pair (hc.pair ho))) fun _ g ↦
    underCode (X := fun i ↦ (F i).X) (D := fun i ↦ (F i).D)
      g.fst g.snd.fst g.snd.snd.fst g.snd.snd.snd

theorem tight (hc : Binary src (fun i ↦ .fractions (c i)))
    (hz : Binary src (fun i ↦ .integerVector (Short.shift (F i).v)))
    (hb : ∀ i, (F i).Good (c i)) (hl : ∀ i, ¬ (F i).loose) :
    Procedure src (fun i ↦ (F i).accept) := by
  let H := fun i ↦ (F i).B.adjugate (pick (fractional (F i).frac))
  have hh : Binary src (fun i ↦ .integerVector (H i)) :=
    Binary.map h.seed (h.point.pair (hz.pair h.basis)) fun _ g ↦
      testCode g.fst g.snd.fst g.snd.snd (fun i ↦ (F i).frac) (fun i ↦ (F i).data.nonsing)
  obtain ⟨o,ho,ok⟩ := h.optimize hc hh
  exact answer (h.affordableCode hc ho) fun i ↦ (F i).yes_iff
    (test_of_fractional (F i).data (pick_spec (fractional (F i).frac))) (hb i) (ok i) (hl i)

theorem two (run : FallbackCode.Priced) (fallback : FallbackCode.Fallback)
    (hc : Binary src (fun i ↦ .fractions (c i)))
    (hb : ∀ i, (F i).Good (c i)) (hl : ∀ i, (F i).loose)
    (hp : ∀ i, (F i).p = 2) :
    Procedure src (fun i ↦ (F i).accept) := by
  obtain ⟨o,ho,ok⟩ := h.optimize hc (h.charge hl)
  apply Procedure.branch (h.affordableCode hc ho)
  · let π := fun i : {i // (F i).affordable (c i) (o i)} ↦ i.1
    exact (h.pull π).odd (r := fun i ↦ (o (π i)).getD 0) run fallback
      (hc.pull π) (ho.snd.pull π) fun i ↦ (F (π i)).odd_of_affordable
        (hl (π i)) (hp (π i)) (hb (π i)) (ok (π i)) i.2
  exact (h.pull Subtype.val).decideFalse fun i ↦ (F i.1).no_qualified
    (hl i.1) (hb i.1) (ok i.1) i.2

end Read
end GroupOptimization.TrimodularIP.UnitBox.Stage
