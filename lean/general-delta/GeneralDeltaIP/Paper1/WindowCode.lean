import GeneralDeltaIP.Paper1.Translation

/-! # Strongly polynomial localization and coefficient reduction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Normalize
open TrimodularIP.PriceReduction

variable {Ω : Type} {E : Env Ω} {D g : ℕ} {I : Ω → Box} {a : ∀ i, Window (I i) D g}

theorem basis (h : ∀ i, (I i).Promised D g) (arg : Act E fun i ↦ (I i).input) :
    ∃ b : ∀ i, Basis (I i) D, Act E fun i ↦ .integerMatrix (b i).H := by
  let U := fun i ↦ Box.H (h i)
  have cap (i) : Cap.rho (Cap.rowSpace (U i)) ≤ D := by
    rw [(Box.present (h i)).2,Cap.rho_dual]
    exact Cap.rho_le_iff.mpr (h i).2.1
  have small : Computes E (fun i v ↦ ∃ b : Basis (I i) D, v = .integerMatrix b.H) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun _ t ↦ ?_
    have u := Box.equationsCode h t.snd.snd.fst
    have data : SP _ (fun i ↦ RecoverRegular.capSource (U i)) :=
      t.fst.both (t.snd.snd.fst.len.both u)
    obtain ⟨p,H,code,ok⟩ := Terminals.shorten D (H := U) data cap
    exact ⟨_,code.snd.snd,fun i ↦ ⟨⟨p i,H i,(ok i).2.1,(ok i).2.2.1,
      (ok i).2.2.2.trans (Box.present (h i)).2⟩,rfl⟩⟩
  obtain ⟨_,code,ok⟩ := small
  choose b he using ok
  exact ⟨b,actCongr code he⟩

theorem delta_code {n : Ω → ℕ} (D g : ℕ) (h : SP E fun i ↦ .idx (n i)) :
    SP E fun i ↦ .idx (delta D g (n i)) :=
  (h.add (.const E g)).mul (.const E D)

theorem price_code {n : Ω → ℕ} {w : ∀ i, Vec ℤ (n i)} (D g : ℕ)
    (h : SP E fun i ↦ .integerVector (w i)) :
    SP E fun i ↦ .integerVector (price D g (w i)) := by
  apply (h.len.eq (Run.zero E)).branchOn
  · intro F l
    exact (h.pull l).congr fun i ↦ by rw [price,ite_eq_left i.property]
  intro F l
  have u := h.pull l
  have m := (u.len.mul ((Run.const F 2).mul (delta_code D g u.len))).add (Run.one F)
  have hc := roundCode u m (fun i ↦ Nat.pos_of_ne_zero i.property) (fun _ ↦ Nat.succ_pos _)
  exact hc.congr fun i ↦ by rw [price,ite_eq_right i.property]; rfl

namespace Window

theorem limits (t : SP E fun i ↦ (I i).input)
    (x : SP E fun i ↦ .integerVector (a i).x) :
    (SP E fun i ↦ .integerVector (a i).lo) ∧ SP E fun i ↦ .integerVector (a i).hi := by
  have v := t.snd.snd.snd.snd
  have d := (delta_code D g x.len).castQ
  constructor
  · refine x.len.vector fun _ l j ↦ ?_
    have y := (v.fst.pull l).get (i := fun i ↦ i.2) j
    have z := ((x.pull l).entry j).subQ (d.pull l)
    exact (y.fst.holds.iteQ (z.maxQ y.snd) z).congr fun i ↦ by
      cases e : (I i.1).lower i.2 <;> simp [lo,Local.Cut.low,e]
  refine x.len.vector fun _ l j ↦ ?_
  have y := (v.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have z := ((x.pull l).entry j).addQ (d.pull l)
  exact (y.fst.holds.iteQ (z.minQ y.snd) z).congr fun i ↦ by
    cases e : (I i.1).upper i.2 <;> simp [hi,Local.Cut.high,e]

theorem act (arg : Act E fun i ↦ (I i).input) (x : Act E fun i ↦ .integerVector (a i).x)
    (w : Act E fun i ↦ .integerVector (a i).w) (b : Act E fun i ↦ .integerMatrix (a i).B.H) :
    Act E fun i ↦ .pair (.integerVector (a i).lo) (a i).source.input := by
  refine computeAct arg.fst (arg.pair (x.pair (w.pair b))) fun F hs t ↦ ?_
  have v := t.fst.snd.fst
  have y := t.snd.fst
  have H := t.snd.snd.snd
  obtain ⟨l,u⟩ := limits (a := a) t.fst y
  have lab : ISP F (fun i ↦ (a i).shifted.input) := by
    refine (v.evaluateZ (x := fun i ↦ (a i).lo) l hs).share hs fun _ r z ↦ ?_
    have h := v.pull r
    exact (h.fst.both (h.snd.fst.both
      (h.labellingGroup.groupSub (a := fun i ↦ (I i).L.r)
        (b := fun i ↦ evaluate (I i).L.γ (a i).lo) h.snd.snd z))).integer (r.silent hs)
  have rad := ((Run.const F 2).mul (delta_code D g y.len)).add (Run.const F 2)
  have cost := price_code D g t.snd.snd.fst
  exact (l.integer hs).pair ((t.fst.fst.integer hs).pair
    ((H.both (H.matrixVecZ (y.subHeights l))).integer hs |>.pair
      (lab.pair (((u.subHeights l).both (cost.both rad)).integer hs))))

end Window
end Normalize

end GroupOptimization.GeneralDeltaIP.Paper.S1
