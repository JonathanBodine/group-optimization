import GeneralDeltaIP.AstraPlanar.FlowDrawing
import GeneralDeltaIP.AstraPlanar.Restore
import GeneralDeltaIP.AstraPlanar.Dimensions

/-! # The two flow minima before and after deleting the fixed arcs -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Finset
variable {T : Table} {L : Layout} {Ω : Finset Triple} {l u : Triple} {ρ : ℕ} {f : Triple → ℤ}

theorem binary_price (x : Fin (data L).a → ℤ) :
    binaryCost (data L) x = L.gadget.price x - (data L).K := by
  change binaryCost (data L) x = (data L).K + binaryCost (data L) x - (data L).K
  omega

theorem deleted (h : Given T ρ l u f) (dom : ∀ q, q ∈ Ω ↔ Box l u q)
    (v : L.gadget.Valid T) :
    minimum (data L) Ω f (data L).base (binaryCost (data L)) (binary (data L)) := by
  constructor
  · intro q x hx
    obtain ⟨ok,eq⟩ := (binary_iff _ _ _).mp hx
    obtain ⟨a,b⟩ := key_inside v h (x:=x) ok
    change L.gadget.key x = _ at eq
    rw [← eq,dom,binary_price]
    exact ⟨a,sub_le_sub b le_rfl⟩
  · intro q hq
    obtain ⟨x,ok,key,c⟩ := key_reached v h ((dom _).mp hq)
    refine ⟨x,(binary_iff _ _ _).mpr ⟨ok,key⟩,?_⟩
    exact (binary_price (L:=L) x).trans (congrArg (· - (data L).K) c)

theorem shifted (h : Given T ρ l u f) (dom : ∀ q, q ∈ Ω ↔ Box l u q)
    (v : L.gadget.Valid T) (b : (data L).base ∈ W) :
    minimum (data L) Ω f 0 (data L).cost (full (data L)) := by
  unfold minimum
  simp only [zero_add,dom]
  exact represents v h _ _ (full_iff _ b)

theorem certify (h : Given T ρ l u f) (dom : ∀ q, q ∈ Ω ↔ Box l u q)
    (fit : L.Fits T) (eq : L.C = f) (sub : ∀ q, L.inside q → Box l u q)
    (d : ∀ i, L.d i ≤ 2*ρ)
    (flow : Outside (triangle (data L)) (port (data L)))
    (face : Outside (corners (data L)) (leaf (data L))) : Correct (data L) ρ Ω f := by
  have b := fit.admits (show Slots L.p L.m (range L.p) from
    ⟨range_mono (by omega),card_range _⟩)
  have v := body_valid fit (plucker fit sub (eq.symm ▸ h.roots))
  obtain ⟨s,t⟩ := sizes fit d
  refine ⟨(dom _).mpr (sub _ b),?_,?_,flow,connected L,flow.loopless,s,
    (data L).width_one _,shifted h dom v b.1,
    face,restored_connected _,face.loopless,t,bounded _,
    tension_cost _ dom (represents v h _ _ (potential_iff fit)),private_end L,deleted h dom v⟩
  · intro q hq
    obtain ⟨j,rfl,_⟩ := h.costs.attains _ ((dom q).mp hq)
    exact lexicographic fit _ (fit.covers j)
  · rw [← eq]
    rfl

end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
