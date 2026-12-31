import GeneralDeltaIP.LabelRec.Proposals

/-! # Group-labelled maximum weight stable sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

namespace Labelled

private structure Case (g r : ℕ) where
  n : ℕ
  G : Graph (Fin n)
  A : Finset (Fin n)
  L : Labelling.{0} n
  w : Fin n → ℤ
  order : L.m ≤ g
  pack : Pack G A r

theorem solve {g r : ℕ} (search : OnCut g r) : At g r := by
  by_contra bad
  let D := ICode × ℕ × ℕ
  let acc := fun (i : Case g r) (out : Value) ↦ ∃ a, optimal i.G i.A i.L i.w a ∧
    out = a.encode (Numbering.fin i.n)
  let input := fun i : Case g r ↦ request i.G i.A i.L i.w
  have miss (p : D) : ∃ i : Case g r,
      ¬ Runs p.1 p.2.1 p.2.2 (Gain.cost (input i)) (input i) (acc i) := by
    by_contra h
    exact bad ⟨p.1,p.2.1,p.2.2,fun {n} G A L w order pack ↦
      not_not.mp fun no ↦ h ⟨⟨n,G,A,L,w,order,pack⟩,no⟩⟩
  choose f hf using miss
  let src := fun i ↦ input (f i)
  have arg : Binary src src := Binary.arg _ _
  obtain ⟨a,ok,code⟩ := optimize search (Ω := D) (src := src) (n := fun i ↦ (f i).n)
    (G := fun i ↦ (f i).G) (A := fun i ↦ (f i).A)
    (L := fun i ↦ (f i).L) (w := fun i ↦ (f i).w)
    arg (fun i ↦ (f i).order) (fun i ↦ (f i).pack)
  obtain ⟨q,d,e,run⟩ := code.finish
  let i : D := (q,d,e)
  obtain ⟨t,v,he,hn,ht,hb,hv⟩ := run i
  exact hf i ⟨t,v,he,hn,ht,hb,a i,ok i,hv⟩

end Labelled

theorem labelledPricing : LabelledPricing := by
  intro g r
  induction r with
  | zero => exact Labelled.solve (Labelled.emptyCut g)
  | succ r ih => exact Labelled.solve (Labelled.cutStep ih)

end GroupOptimization.GeneralDeltaIP.Stable
