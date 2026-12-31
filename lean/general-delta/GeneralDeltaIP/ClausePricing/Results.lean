import GeneralDeltaIP.ClausePricing.Code

/-! # Uniform pricing with a finite group and signed binary constraints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

private structure Case (g r : ℕ) where
  n : ℕ
  C : System (Fin n)
  w : Fin n → ℤ
  L : Labelling.{0} n
  order : L.m ≤ g
  pack : Packing C r

theorem pricing : Pricing := by
  intro g r
  by_contra bad
  let D := ICode × ℕ × ℕ
  let req := fun i : Case g r ↦ input i.C i.w i.L
  let acc := fun (i : Case g r) (out : Value) ↦ ∃ a, answer i.C i.w i.L a ∧
    out = a.encode (Numbering.fin i.n)
  have miss (p : D) : ∃ i : Case g r,
      ¬ Runs p.1 p.2.1 p.2.2 (Gain.cost (req i)) (req i) (acc i) := by
    by_contra h
    exact bad ⟨p.1,p.2.1,p.2.2,fun {n} C w L order pack ↦
      not_not.mp fun no ↦ h ⟨⟨n,C,w,L,order,pack⟩,no⟩⟩
  choose f hf using miss
  let src := fun i ↦ req (f i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨a,ok,code⟩ := optimize (Ω := D) (src := src) (n := fun i ↦ (f i).n)
    (C := fun i ↦ (f i).C) (L := fun i ↦ (f i).L) (w := fun i ↦ (f i).w)
    arg (fun i ↦ (f i).order) (fun i ↦ (f i).pack)
  obtain ⟨q,d,e,run⟩ := code.finish
  let i : D := (q,d,e)
  obtain ⟨t,v,he,hn,ht,hb,hv⟩ := run i
  exact hf i ⟨t,v,he,hn,ht,hb,a i,ok i,hv⟩

end GroupOptimization.GeneralDeltaIP.Stable.Clause
