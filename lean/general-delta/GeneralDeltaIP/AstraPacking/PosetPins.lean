import GeneralDeltaIP.AstraPacking.PosetMax

/-! # Theorem 17.3. Pins for upsets of a strip in the cographic case -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraPacking.Word

open Finset
open scoped Classical

namespace Pin

variable {G V : Type} [AddCommGroup G] {f : V → G}
  {Y : Finset V} {x : V}


variable [Fintype V] [PartialOrder V] {S : Set G} {H : AddSubgroup G}

/-- Every period is the sum on an upset. First take all elements above Y,
then add a subset of Y correcting the difference. -/
theorem inside (groups : ContainsGroups S H)
    (ok : ∀ X : Finset V, (∀ x ∈ X, ∀ y, x ≤ y → y ∈ X) → ∑ x ∈ X, f x ∈ S)
    (h : Good f Y) : periods (sums f Y) ≤ H := by
  apply groups
  intro g hg
  let A := univ.filter (above Y)
  have d : (∑ x ∈ A, f x) ∈ periods (sums f Y) :=
    (periods _).sum_mem (fun x a ↦ h.top x (mem_filter.mp a).2)
  have z : 0 ∈ sums f Y := mem.mpr ⟨∅,empty_subset _,sum_empty⟩
  have s : g - ∑ x ∈ A, f x ∈ sums f Y := by
    simpa only [add_zero] using ((periods _).sub_mem hg d) 0 z
  obtain ⟨U,sub,t⟩ := mem.mp s
  have disj : Disjoint U A :=
    disjoint_left.mpr fun x u a ↦ h.anti x (sub u) (mem_filter.mp a).2
  have u : ∀ x ∈ U ∪ A, ∀ y, x ≤ y → y ∈ U ∪ A := by
    intro x hx y le
    rcases le.eq_or_lt with rfl|lt
    · exact hx
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rcases mem_union.mp hx with hy|ha
    · exact ⟨x,sub hy,lt⟩
    obtain ⟨v,hv,p⟩ := (mem_filter.mp ha).2
    exact ⟨v,hv,lt_trans p lt⟩
  have w := ok _ u
  rwa [sum_union disj,t,sub_add_cancel] at w

end Pin

open Pin

/-- At most |G|−1 pins suffice, even for a trivial group. -/
theorem strictPins {G V : Type} [AddCommGroup G] [Fintype G] [Fintype V] [PartialOrder V]
    {S : Set G} {H : AddSubgroup G} (groups : ContainsGroups S H) (f : V → G)
    (ok : ∀ X : Finset V, (∀ x ∈ X, ∀ y, x ≤ y → y ∈ X) → ∑ x ∈ X, f x ∈ S) :
    ∃ Y : Finset V, Y.card < Fintype.card G ∧
      ∀ X : Finset V, (∀ x ∈ X, ∀ y, x ≤ y → y ∈ X) →
        (∑ x ∈ X, f x) ∉ H → ∃ y ∈ Y, y ∈ X := by
  obtain ⟨Y,h,stop⟩ := Pin.finish f
  refine ⟨Y,h.short.trans_le (card_le_univ _),?_⟩
  intro X up out
  by_contra! miss
  apply out
  apply Pin.inside groups ok h
  refine (periods _).sum_mem fun x hx ↦ ?_
  by_contra bad
  exact stop x ⟨fun y hy le ↦ miss y hy (up x hx y le),bad⟩

theorem pins {G V : Type} [AddCommGroup G] [Fintype G] [Fintype V] [PartialOrder V]
    {S : Set G} {H : AddSubgroup G} (groups : ContainsGroups S H) (f : V → G)
    (ok : ∀ X : Finset V, (∀ x ∈ X, ∀ y, x ≤ y → y ∈ X) → ∑ x ∈ X, f x ∈ S) :
    ∃ Y : Finset V, Y.card ≤ Fintype.card G ∧
      ∀ X : Finset V, (∀ x ∈ X, ∀ y, x ≤ y → y ∈ X) →
        (∑ x ∈ X, f x) ∉ H → ∃ y ∈ Y, y ∈ X := by
  obtain ⟨Y,b,h⟩ := strictPins groups f ok
  exact ⟨Y,b.le,h⟩

end GroupOptimization.GeneralDeltaIP.AstraPacking.Word
