import TrimodularIP.SearchCode.Stage

/-! # Certifying the charged position chart, with or without transfer -/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox.Stage

open Matrix Circuits GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP Polyhedra Margin
open GroupOptimization.TrimodularIP.Positive Chart
open scoped Classical

variable (I : Stage)

theorem certify (hl : I.loose) (hp : I.p = 3) {u : Point I.n}
    {b : I.X.Tight u → ℝ} {δ : ℝ}
    (hb : I.X.OptimalPrices u I.w b)
    (hg : GapOK (gap I.w I.t u) δ) (hd : 0 ≤ δ)
    (hlost : I.X.lostMass u (liftQ I.v) b ≤ δ) : (I.job hl hp).Certified := by
  have h := (I.atPrime hp).coordinates
  obtain ⟨hm,he⟩ := Chart.mass (I.atPrime hp) (I.charge hl hp) (I.job hl hp).test
  refine ⟨hm,fun x hx ↦ ⟨_,h.loss_price hb.lower hg,
    hb.loss_bound h I.vertex.1 hg hx.1 hx.2,?_⟩⟩
  intro y hy ha hl
  obtain ⟨z,_,hz⟩ := hb.cheap_target h I.vertex.1 hg hd hlost he hy ha hl
  exact ⟨z,hz⟩

theorem self_certified (hl : I.loose) (hp : I.p = 3)
    {c : Fractions I.m} (hb : I.Good c) : (I.job hl hp).Certified :=
  I.certify hl hp hb.1 ⟨hb.2,.inl rfl⟩ le_rfl (I.X.lost_self _ _).le

variable {Ω : Type} {F : Ω → Stage} {src : Ω → Value}

theorem Read.three (h : Read src F) (run : FallbackCode.Fallback)
    (hl : ∀ i, (F i).loose) (hp : ∀ i, (F i).p = 3)
    (hc : ∀ i, ((F i).job (hl i) (hp i)).Certified) :
    Procedure src (fun i ↦ (F i).accept) :=
  LooseJob.three (F := fun i ↦ (F i).job (hl i) (hp i))
    (e := fun _ ↦ .bit false) run hc
    (h.prepare hl hp (Binary.map h.seed h.point fun D _ ↦ Run.no D))

def δ (c : Fractions I.m) (r : Vec ℤ I.n) := I.prices c ⬝ᵥ realVec (I.D *ᵥ r)

def smallGap (c : Fractions I.m) (r : Vec ℤ I.n) :=
  0 < I.δ c r ∧ gap I.w I.t (liftQ I.v) ≤ 2 * I.δ c r

structure Odd (c : Fractions I.m) (r : Vec ℤ I.n) : Prop where
  loose : I.loose
  two : I.p = 2
  good : I.Good c
  optimal : (I.X.vertexLabel (liftQ I.v) I.D I.z (I.H loose) 2).Answer (I.prices c) (some r)
  cost : I.δ c r ≤ gap I.w I.t (liftQ I.v)

variable {I} {c : Fractions I.m} {r : Vec ℤ I.n}

theorem Odd.ray (h : I.Odd c r) : PositionRay I.D r :=
  odd_minimum_ray (I.atPrime h.two).coordinates (I.job h.loose h.two).test
    h.good.1.lower h.optimal

theorem Odd.positive (h : I.Odd c r)
    (hy : I.X.Feasible (pointAt I.B (liftQ I.v) (realVec r))) :
    I.X.TrialAnswer I.w I.t I.T true :=
  trial_yes (qualified_of_label h.good.1 (I.atPrime h.two).coordinates
    (I.job h.loose h.two).test h.optimal.1 h.cost hy)

theorem Odd.gap_ok (h : I.Odd c r) (hn : ¬ I.smallGap c r) :
    0 ≤ I.δ c r ∧ GapOK (gap I.w I.t (liftQ I.v)) (I.δ c r) := by
  have hd : 0 ≤ I.δ c r := dotProduct_nonneg_of_nonneg h.good.1.lower (by
    rw [realVec_mulVec]; exact h.ray.nonneg)
  refine ⟨hd,h.good.2,?_⟩
  rcases hd.eq_or_lt with e|e
  · exact .inl e.symm
  exact .inr (lt_of_not_ge fun hg ↦ hn ⟨e,hg⟩)

end GroupOptimization.TrimodularIP.UnitBox.Stage
