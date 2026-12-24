import TrimodularIP.SearchCode.LooseJob

/-! # Lemma 3.4 within Lemma 3.5, including the failed inner search -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.LooseJob

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

variable (I : LooseJob 3)

/-- The loss functional is used only for the guarantee following a failed
price search. The executable never needs its coefficients. -/
structure Certified : Prop where
  mass : MassRows I.D (I.X.slabs (liftQ I.v) I.B) I.H
  loss : ∀ u, I.X.LPQuery I.w I.t u →
    ∃ L : Point I.n →ₗ[ℝ] ℝ, ConePrice I.D L ∧ L (coordinatesOf I.B (liftQ I.v) u) ≤ 2 ∧
      ∀ y : Vec ℤ I.n, InQ3 I.D (I.X.slabs (liftQ I.v) I.B) (realVec y) →
        TargetResidue I.H y → L (realVec y) ≤ 1 → ∃ x, I.X.Qualifies I.w I.t x

def price (s : I.Near) : PriceJob :=
  FallbackCode.job I.X I.w I.t s.val.val (liftQ I.v) I.B I.D I.z I.H (I.u s)
    (I.positions s) I.T (I.positions_val s) I.pos

theorem no_prices (h : I.Certified) (s : I.Near) (he : (I.price s).problem.S = ∅) :
    I.X.TrialAnswer I.w I.t I.T true := by
  refine ⟨fun _ ↦ rfl,fun R hR hT _ ↦ ?_⟩
  obtain ⟨L,hl,hv,hy⟩ := h.loss _ (I.query s)
  have hq := I.chart.in_slab (I.query s).1
  obtain ⟨y,hq,ht,he⟩ := (I.price s).failure (pad_mass h.mass)
    (pad_box.mpr hq) (pad_price hl) hv he R hR hT
  exact hy y (pad_box.mp hq) ht he

theorem price_reply (h : I.Certified) (s : I.Near) {out : Value} {e : Value}
    (he : (I.price s).problem.result out) :
    (I.outer e).Tagged (I.u s) (OuterJob.unbox out) := by
  rcases he with ⟨a,rfl,ha⟩|⟨rfl,hf⟩
  · exact OuterJob.tagged (I := I.outer e) (out := a) ha
  exact .inl ⟨.bit true,rfl,I.no_prices h s hf⟩

section
variable {Ω : Type} {F : Ω → LooseJob 3} {src e : Ω → Value} {s : ∀ i, (F i).Near}

theorem preparePrice : Binary (source F e s) (fun i ↦ ((F i).price (s i)).src) := by
  have a := arg (F := F) (s := s) (e := e)
  have b := a.fst.snd.snd.snd
  have c := b.snd.snd
  exact a.fst.fst.pair (c.fst.pair (c.snd.fst.pair
    (location.pair (b.fst.pair payload))))

theorem priceProgram (run : FallbackCode.Fallback)
    (hc : ∀ i, (F i).Certified) :
    Procedure (source F e s) (fun i ↦ ((F i).outer (e i)).Tagged ((F i).u (s i))) := by
  let J := fun i ↦ (F i).price (s i)
  have hm (i) := pad_mass (hc i).mass
  have h : PriceJob.Fallback J :=
    run (X := fun i ↦ (F i).X) (v := fun i ↦ liftQ (F i).v) (u := fun i ↦ (F i).u (s i))
      (w := fun i ↦ (F i).w) (s := fun i ↦ (s i).val.val) (x := fun i ↦ (F i).positions (s i))
      (fun i ↦ (F i).full) (fun i ↦ (F i).minors) (fun i ↦ (F i).chart)
      (fun i ↦ (F i).test) (fun i ↦ ((F i).query (s i)).1) (fun i ↦ (F i).slack (s i))
      (fun i ↦ (F i).positions_val (s i)) (fun i ↦ (F i).circuit) (fun i ↦ (F i).pos) hm
  obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp
    (PriceJob.inner h (fun i ↦ ⟨_,_,hm i⟩))
  have a := arg (F := F) (s := s) (e := e)
  have b := OuterJob.unboxCode (J := J) a.fst.fst (preparePrice.seq hv) ok
  exact b.result fun i ↦ (F i).price_reply (hc i) (s i) (ok i)

theorem three (run : FallbackCode.Fallback)
    (hc : ∀ i, (F i).Certified)
    (prep : Binary src (fun i ↦ ((F i).outer (e i)).src)) :
    Procedure src (fun i ↦ ((F i).outer (e i)).accept) := by
  apply threshold prep
  exact priceProgram (F := fun i : Requests F ↦ F i.1) (e := fun i ↦ e i.1)
    (s := fun i ↦ i.2) run (fun i ↦ hc i.1)

end
end GroupOptimization.TrimodularIP.UnitBox.LooseJob
