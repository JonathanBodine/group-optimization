import TrimodularIP.Adaptive.TokenCode
import TrimodularIP.SearchCode.LooseJob
import TrimodularIP.SearchCode.OddCode

/-! # Lemma 3.5, the small-gap representative call -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.LooseJob

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

variable (I : LooseJob 2)

/-- Uniform price promise at every query of the outer separation search. -/
structure Small (a : Fractions I.m) : Prop where
  lower : 0 ≤ liftQ a.val ∘ (Subtype.val : I.X.Tight (liftQ I.v) → Fin I.m)
  pay : ∀ r, PositionRay I.D r → ¬ (2:ℤ) ∣ I.H ⬝ᵥ r →
    1 ≤ (liftQ a.val ∘ Subtype.val) ⬝ᵥ realVec (I.D *ᵥ r)
  budget : ∀ u, I.X.LPQuery I.w I.t u →
    (liftQ a.val ∘ Subtype.val) ⬝ᵥ (realMat I.D *ᵥ coordinatesOf I.B (liftQ I.v) u) ≤ 2

theorem small_bill {r : Vec ℤ I.n} {c : Fractions I.m}
    (hb : I.X.OptimalPrices (liftQ I.v) I.w (liftQ c.val ∘ Subtype.val))
    (hy : (I.X.vertexLabel (liftQ I.v) I.D I.z I.H 2).Answer
      (liftQ c.val ∘ Subtype.val) (some r))
    (hd : 0 < (liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (I.D *ᵥ r))
    (hg : gap I.w I.t (liftQ I.v) ≤ 2 * ((liftQ c.val ∘ Subtype.val) ⬝ᵥ realVec (I.D *ᵥ r))) :
    I.Small (bill I.X c _ (scaled_pos hd)) := by
  constructor
  · rw [bill_val hd]; exact oddPrices_nn hb.lower hd
  · rw [bill_val hd]; exact oddPrices_pay I.chart I.test hb hy hd
  intro u hu
  rw [bill_val hd]
  exact oddPrices_budget I.feasible I.chart hb hu.1 hu.2 hd hg

section
variable {Ω : Type} {F : Ω → LooseJob 2} {src : Ω → Value}
    {a : ∀ i, Fractions (F i).m} {s : ∀ i, (F i).Near}

theorem smallProgram (run : FallbackCode.Priced) (hc : ∀ i, (F i).Small (a i)) :
    Procedure (source F (fun i ↦ .fractions (a i)) s)
      (fun i ↦ ((F i).outer (.fractions (a i))).Tagged ((F i).u (s i))) := by
  let e := fun i ↦ Value.fractions (a i)
  have b := arg (F := F) (s := s) (e := e)
  have c := b.fst.snd.snd.snd.snd.snd
  have q := payload (F := F) (s := s) (e := e)
  have h := run (fun _ : Ω ↦ 2340) (X := fun i ↦ (F i).X) (v := fun i ↦ liftQ (F i).v)
    (u := fun i ↦ (F i).u (s i)) (w := fun i ↦ (F i).w) (s := fun i ↦ (s i).val.val)
    (x := fun i ↦ (F i).positions (s i)) (p := fun _ ↦ 2) (c := a)
    b.fst.fst q.fst q.snd.fst q.snd.snd c.fst c.snd.fst location
    (Binary.map b.fst.fst b (fun E _ ↦ Run.const E 2)) c.snd.snd
    (Binary.map b.fst.fst c.fst (fun _ g ↦ budgetFixed 2340 g.len))
    (fun i ↦ (F i).full) (fun i ↦ (F i).minors) (fun i ↦ (F i).chart)
    (fun i ↦ (F i).test) (fun i ↦ ((F i).query (s i)).1) (fun i ↦ (F i).slack (s i))
    (fun i ↦ (F i).positions_val (s i)) (fun i ↦ (F i).circuit) (fun i ↦ (hc i).lower)
    (fun i ↦ (hc i).pay)
    (fun i ↦ by push_cast; linarith [(hc i).budget _ ((F i).query (s i))])
  exact h.mono fun i _ hi ↦ OuterJob.tagged (I := (F i).outer (e i)) hi

theorem small (run : FallbackCode.Priced) (hc : ∀ i, (F i).Small (a i))
    (prep : Binary src (fun i ↦ ((F i).outer (.fractions (a i))).src)) :
    Procedure src (fun i ↦ ((F i).outer (.fractions (a i))).accept) := by
  apply threshold prep
  exact smallProgram (F := fun i : Requests F ↦ F i.1) (a := fun i ↦ a i.1)
    (s := fun i ↦ i.2) run (fun i ↦ hc i.1)

end
end GroupOptimization.TrimodularIP.UnitBox.LooseJob
