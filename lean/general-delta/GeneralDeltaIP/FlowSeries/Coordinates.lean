import GeneralDeltaIP.FlowSeries.Single

/-! # Counting contributing steps and changes at the original key -/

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

def active (D : J.Series I) (S : Finset I) := S.filter fun l ↦ D.step l ≠ 0

theorem Tight.coordinates (h : D.Tight S z) (i : Fin J.s) (k : Fin 3) :
    |J.move i (z i) k| = ∑ l ∈ S, if D.slot l = i then |D.step l k| else 0 := by
  rw [h.looks.1 i,portion,Finset.sum_apply]
  obtain ⟨u,hu⟩ := h.directions
  let p := fun l ↦ if D.slot l = i then D.step l else 0
  have cf (l : I) : Polyhedra.ConformalTo (p l) (J.move i (u i)) := by
    by_cases e : D.slot l = i
    · subst i
      simpa only [p,ite_true] using (hu l).2
    simp [p,e,Polyhedra.ConformalTo]
  have eq : ∑ l ∈ S, (if D.slot l = i then |D.step l k| else 0) =
      ∑ l ∈ S, |p l k| := by
    apply sum_congr rfl
    intro l _
    by_cases e : D.slot l = i <;> simp [p,e]
  rw [eq]
  change |∑ l ∈ S, p l k| = _
  rcases same_sign cf k with a|a
  · rw [abs_of_nonneg (sum_nonneg fun l _ ↦ a l)]
    exact sum_congr rfl fun l _ ↦ (abs_of_nonneg (a l)).symm
  rw [abs_of_nonpos (sum_nonpos fun l _ ↦ a l),← sum_neg_distrib]
  exact sum_congr rfl fun l _ ↦ (abs_of_nonpos (a l)).symm

theorem Tight.quiet [Fintype G] (h : D.Tight S z) : (J.still z).card < Fintype.card G := by
  let Z := S.filter fun l ↦ D.step l = 0
  have sub : J.still z ⊆ Z.image D.slot := by
    intro i hi
    obtain ⟨ne,zero⟩ := (mem_filter.mp hi).2
    obtain ⟨l,hl,e⟩ : ∃ l ∈ S, D.slot l = i := by
      by_contra! no
      have tag := h.looks.2.1 i
      rw [portion,sum_eq_zero fun j hj ↦ ite_eq_right (no j hj)] at tag
      exact ne ((J.T i).distinct (Prod.ext (sub_eq_zero.mp zero) (sub_eq_zero.mp tag)))
    refine mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,?_⟩,e⟩
    funext k
    have eq := h.coordinates i k
    rw [zero,Pi.zero_apply,abs_zero] at eq
    have le := single_le_sum (f := fun j ↦ if D.slot j = i then |D.step j k| else 0)
      (fun j _ ↦ by split; exact abs_nonneg _; exact le_rfl) hl
    rw [← eq,ite_eq_left e] at le
    exact abs_eq_zero.mp (le.antisymm (abs_nonneg _))
  refine lt_of_le_of_lt ((card_le_card sub).trans card_image_le) ?_
  refine (h.minimal.hereditary (filter_subset _ _)).few_zero ?_
  exact fun j hj ↦ by simp [delta,(mem_filter.mp hj).2,emit_zero]

end Series

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
