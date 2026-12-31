import GeneralDeltaIP.FlowSeries.Projection

/-! # Lifting only the nonzero steps in a minimal solution -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable {I : Type} {D : J.Series I} {S T : Finset I}

namespace Series

omit [AddCommGroup G] in
theorem active_eq {α : Type} [AddCommMonoid α] (f : I → α)
    (zero : ∀ i, D.step i = 0 → f i = 0) :
    ∑ i ∈ D.active S, f i = ∑ i ∈ S, f i := by
  refine sum_subset (filter_subset _ _) fun i hi hn ↦ zero _ ?_
  exact Classical.byContradiction fun h ↦ hn (mem_filter.mpr ⟨hi,h⟩)

theorem Tight.zero (h : D.Tight S z) : ∑ l ∈ S, D.delta l = 0 := by
  rw [← h.looks.balance,effect_eq,h.best.1.1,sub_self]

variable (p : Index D S R)

theorem Tight.projects (h : D.Tight S z) (p : Index D S R) [Fintype G] :
    ∃ L : List (SimpleCycle R.graph), L.length < Fintype.card G ∧
      ∀ w : E → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum =
        ∑ l ∈ (D.active S).attach, w (p.ref l) := by
  let f := R.dart ∘ p.ref
  let g : ↥(D.active S) → G := fun l ↦ D.gain l
  have eq (l) : Values f l = D.delta l.val := p.val l
  have fl : ∑ l ∈ (D.active S).attach, Values f l = 0 := by
    simp_rw [eq]
    rw [sum_attach,active_eq (D := D) D.delta (fun i hi ↦ by simp [delta,hi,emit_zero])]
    exact h.zero
  have sm : Trail.Thin (Values f) g (D.active S).attach := by
    intro T _ flow gain
    have sub : T.image Subtype.val ⊆ S := by
      intro i hi
      obtain ⟨l,_,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp l.property).1
    refine image_eq_empty.mp (h.minimal (T.image Subtype.val) sub ?_ ?_)
    · rw [sum_image Subtype.val_injective.injOn]
      simp_rw [eq] at flow
      exact flow
    rw [sum_image Subtype.val_injective.injOn]
    exact gain
  obtain ⟨L,le,w⟩ := Trail.cycleBound f g _ sm fl
  refine ⟨L.map (mappedCycle R.dart R.gain p.ref),?_,fun z ↦ ?_⟩
  · exact lt_of_eq_of_lt (List.length_map _) le
  exact (mapped_sum R.dart R.gain p.ref L z).trans (w (z ∘ p.ref))

end Series

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
