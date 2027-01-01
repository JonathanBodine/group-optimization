import GeneralDeltaIP.Paper3.KpTestRank
import GeneralDeltaIP.RouteRare.Results
import GeneralDeltaIP.Paper3.KpChargePhysical

/-! # Localization of all but a bounded-dimensional space of tests -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp

open Matrix Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical

variable {E T V M C : Type} [Fintype E] [Fintype T] [Fintype V] [Fintype M] [Fintype C]
  {B : Relations.Rel E T} {q : Arc T → E} {L X U : Space E}
  {I J : Set E} {k h r : ℕ}

open Signed Routing

theorem localize (s : ℕ) : Localize s := by
  intro j z
  let p := 1 + z + 2*j + 2^cliqueBound s*3
  obtain ⟨a,make⟩ := Charge.physical j z p
  let d := 2^j+a+1
  let N := budget d d + a + 1
  refine ⟨N,?_⟩
  intro E M _ _ n W H X t f g R Y P q π r L small model dim flag large
  let G := stars (sees X t f R)
  let test (w : H) : Set (M ⊕ E) := Sum.inl '' locations X t f R w.val
  have count : Fintype.card H ≤ 2^j := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) dim
  obtain ⟨F,b,bd,low,high⟩ := rare G L test d model.full (count.trans (by unfold d; omega))
    (by rw [Fintype.card_fin]; unfold N at large; omega)
  let A : Set (Bits E) := Subtype.val '' Fᶜ
  let Z := ⋃ w ∈ A, locations X t f R w
  have inc : ∀ w ∈ A, locations X t f R w ⊆ Z :=
    fun w hw ↦ Set.subset_iUnion₂_of_subset w hw Set.Subset.rfl
  have eq : Routing.marks test Fᶜ = Sum.inl '' Z := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,v,hv,rfl⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨v,inc _ ⟨w,hw,rfl⟩ hv,rfl⟩
    rintro ⟨v,hv,rfl⟩
    obtain ⟨_,⟨w,hw,rfl⟩,hv⟩ := Set.mem_iUnion₂.mp hv
    exact Set.mem_iUnion₂.mpr ⟨w,hw,v,hv,rfl⟩
  refine ⟨A,Z,?_,?_,inc,?_,?_⟩
  · rintro _ ⟨w,_,rfl⟩
    exact w.property
  · exact Set.iUnion₂_subset fun w _ ↦ loc_support w
  · rw [← eq]
    obtain ⟨D,B,enc,cost⟩ := low
    exact ⟨D,B,enc,cost.trans (by unfold N; omega)⟩
  let w : F → Bits E := fun i ↦ i.val.val
  obtain ⟨m,J,B,e',A',big,pot,rank,lift,light,huge⟩ := make W X t f g R Y P q π r L w
    small model (by unfold N at large; omega)
    ((Fintype.card_subtype_le _).trans (count.trans (Nat.pow_le_pow_right (by decide)
      (show j ≤ p by unfold p; omega)))) (by
      intro i bad
      obtain ⟨D,B,enc,cost⟩ := bad
      exact high i.val i.property ⟨D,B,enc,cost.trans (by unfold d; omega)⟩)
  apply test_rank pot rank A' lift light flag dim
    (by rw [Fintype.card_fin]; unfold p at big; omega)
  intro h hh cost
  have outside : (⟨h,hh⟩ : H) ∉ F := by
    intro hit
    have too := huge ⟨⟨h,hh⟩,hit⟩
    change 4*p < wt (A' h) at too
    unfold p at too
    omega
  exact Submodule.subset_span (show h ∈ A from ⟨⟨h,hh⟩,outside,rfl⟩)

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp
