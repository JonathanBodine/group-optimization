import GeneralDeltaIP.FlowScalar.Projection

/-! # Equivalence of the menu and the scalar network at every key -/

namespace GroupOptimization.GeneralDeltaIP.FlowScalar.Layout

open Finset FlowPrivate

theorem Fits.valid {G : Type} [AddCommGroup G] {L : Layout} {T : Menu G}
    (fit : L.Fits T) (h : T.Exchange) : L.gadget.Valid T := by
  have opt := meshPricing (fit.plucker h)
  refine ⟨L.loopless,?_,?_⟩
  · intro x hx
    obtain ⟨bits,cons⟩ := (L.allowed x).mp hx
    obtain ⟨S,hS,eq⟩ := read_slots bits cons
    obtain ⟨H,g,he⟩ := (gridFlows _ hS).mp ⟨bits,eq⟩
    obtain ⟨j,a,b⟩ := fit.attains _ (fit.admits hS)
    refine ⟨j,a.trans (L.key_eq x hS eq).symm,?_⟩
    erw [L.price_eq,← he,value_eq,b]
    exact sub_le_iff_le_add'.mp ((opt S hS).2 H g)
  intro j
  obtain ⟨S,hS,e⟩ := fit.select (fit.covers j)
  obtain ⟨H,g,eq⟩ := (opt S hS).1
  let x := (wire H : Arc L.p L.m → ℤ) ∘ (arcId L.p L.m).symm
  have ex : wire H = L.expand x := by funext i; simp [expand,x]
  obtain ⟨bits,netx⟩ := (gridFlows _ hS).mpr ⟨H,g,ex⟩
  refine ⟨x,(L.allowed x).mpr ⟨bits,fun _ _ _ ↦ by rw [netx,demand]⟩,
    (L.key_eq _ hS netx).trans e,?_⟩
  rw [L.price_eq,← ex,value_eq,eq,add_sub_cancel, val,e]
  exact fit.minimum j

end GroupOptimization.GeneralDeltaIP.FlowScalar.Layout
