import GeneralDeltaIP.CenterPrice.Results
import GeneralDeltaIP.Preprocess.Results

/-! # Calling a base solver with a supplied display -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open CenterPrice

private theorem replacement_width (J : Base) (v : Value) (I : Box J.n) (c : Fin J.n → ℤ) :
    ((J.replace v).input I c).width ≤ (J.input I c).width + v.width := by
  simp only [Base.replace, Base.input, Value.width]
  omega

/-- Replace the placeholder display in a center query, keeping the same
pins and objective. The supplied seed also covers zero-dimensional queries. -/
theorem BasePricingAt.call {P : Encoding} {D g a : ℕ} (solve : BasePricingAt P D g)
    {Ω : Type} {E : Env Ω} {J : Ω → Center.Data} {z : Ω → Value}
    (seed : Act E (fun _ ↦ Seed.seed true)) (arg : Act E (fun i ↦ (J i).input))
    (extra : Act E z) (ok : ∀ i, Pricing.Eligible D g a (J i))
    (valid : ∀ i, P (J i).n (Cap.rowSpace (J i).sys.T) (z i))
    (time : Time E.N (fun i ↦ (J i).size + (J i).input.width))
    (small : Time E.N (fun i ↦ (z i).width)) :
    Computes E (fun i v ↦ Pricing.reply (some (J i)) v) := by
  let F := fun i ↦ (⟨J i,ok i⟩ : Request D g a)
  let B := fun i ↦ (base (F i)).replace (z i)
  have h : ∀ i, (B i).Ready P D g := fun i ↦
    ⟨(ok i).full,Cap.rho_le_iff.mpr (ok i).cap,(ok i).order,valid i⟩
  have original := encode (F := F) seed arg
  let query' := fun i ↦ (B i).input (box (F i)) (J i).c.num
  have data : Act E query' :=
    original.fst.pair (original.snd.fst.pair (extra.pair original.snd.snd.snd))
  have dim : Time E.N (fun i ↦ (J i).input.width) := time.mono fun _ ↦ Nat.le_add_left ..
  have width : Time E.N (fun i ↦ (query (F i)).width) :=
    (dim.add (.const 3)).mono fun i ↦ query_width (F i)
  have bound : Time E.N (fun i ↦ (query' i).width) :=
    (width.add small).mono fun i ↦ replacement_width (base (F i)) (z i) (box (F i)) (J i).c.num
  have t : Time E.N (fun i ↦ cost (query' i)) := (wordBound data).add bound
  obtain ⟨q,d,e,run⟩ := solve
  obtain ⟨out,code,best⟩ := subroutine data t fun i ↦
    run (B i) (h i) (box (F i)) (J i).c.num
  choose tag v he hv using fun i ↦ decode (F i) (best i)
  refine ⟨_,?_,hv⟩
  exact mapAct seed (actCongr code he) fun H x ↦
    x.fst.both (x.fst.holds.ite ((Run.no H).both x.snd) x.snd)

end GroupOptimization.GeneralDeltaIP.Gain
