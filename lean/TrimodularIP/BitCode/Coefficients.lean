import TrimodularIP.BitCode.Dependence

/-!
# The row supplied by modular elimination
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable (I : Job)

/-- Scatter the computed kernel row back to physical indices. -/
def coeff (i : Fin I.m) := ∑ j, if I.order j = i then I.localRow j else 0

theorem coeff_at (j : Fin I.n) : I.coeff (I.order j) = I.localRow j := by
  simp [coeff,I.injective.eq_iff]

theorem coeff_other {i : Fin I.m} (h : i ∉ Set.range I.order) : I.coeff i = 0 :=
  sum_eq_zero fun j _ ↦ ite_eq_right (fun e ↦ h ⟨j,e⟩)

theorem computed_dependence : I.X.Dependence I.J I.p I.coeff := by
  refine ⟨fun i hi ↦ ?_,?_,fun x ↦ ?_⟩
  · by_cases h : i ∈ Set.range I.order
    · obtain ⟨j,rfl⟩ := h
      exact (I.coeff_at j).trans (I.vanishes hi)
    exact I.coeff_other h
  · refine ⟨I.order (Short.Basis.pivotCol I.entry),?_⟩
    rw [I.coeff_at,I.local_spec.1]
    rcases I.prime with hp|hp <;> rw [hp] <;> decide
  have he : I.localRow ⬝ᵥ (I.block *ᵥ x) = I.coeff ⬝ᵥ (I.X.Q *ᵥ x) := by
    apply Fintype.sum_of_injective I.order I.injective
    · intro i hi
      rw [I.coeff_other hi,zero_mul]
    intro j
    rw [I.coeff_at]
    rfl
  rw [← he]
  exact I.local_spec.2.2 x

theorem close_computed : I.X.CloseRows I.u I.K I.J I.p I.coeff :=
  ⟨I.prime,I.close.choose_spec.independent,I.computed_dependence,I.close.choose_spec.distance⟩

end GroupOptimization.TrimodularIP.Nearby.Job
