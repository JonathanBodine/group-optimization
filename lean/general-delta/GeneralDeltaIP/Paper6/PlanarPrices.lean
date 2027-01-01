import GeneralDeltaIP.Paper6.PlanarRoots

/-! # Reading and routing exact scalar-table costs on the priced grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Planar

open Finset FlowScalar ResiduePatterns FlowPrivate GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


variable {G : Type} [AddCommGroup G] {T : Menu G}
  {R : ℕ} {lo hi : Triple} {C : Triple → ℤ} {L : Layout}

open Layout

theorem body_valid (fit : L.Fits T) (h : Plucker L.p L.m L.val) : L.gadget.Valid T := by
  have opt := meshPricing h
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
  rw [L.price_eq,← ex,value_eq,eq,add_sub_cancel, Layout.val,e]
  exact fit.minimum j


theorem key_inside (v : L.gadget.Valid T) (h : Given T R lo hi C) {x}
    (ok : L.gadget.Allowed x) :
    Tables.Box lo hi (L.gadget.key x) ∧ C (L.gadget.key x) ≤ L.gadget.price x := by
  obtain ⟨j,e,c⟩ := v.read x ok
  rw [← e]
  exact ⟨h.costs.inBox j,(h.costs.lower j).trans c⟩

theorem key_reached (v : L.gadget.Valid T) (h : Given T R lo hi C) {q}
    (box : Tables.Box lo hi q) :
    ∃ x, L.gadget.Allowed x ∧ L.gadget.key x = q ∧ L.gadget.price x = C q := by
  obtain ⟨j,e,c⟩ := h.costs.attains q box
  obtain ⟨x,ok,k,p⟩ := v.route j
  have le := (key_inside v h ok).2
  rw [k,e] at le
  exact ⟨x,ok,k.trans e,le_antisymm (p.trans_eq c) le⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Planar
