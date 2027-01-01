import GeneralDeltaIP.Paper2.FlagPivots

/-! # Extending arbitrary prescribed bases and extending integer functionals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag

open Matrix Module Saturation Cap GroupConstrainedIP Finset Polyhedra
open scoped Classical

variable {h k r n D : ℕ} {X Y : Submodule ℚ (Fin n → ℚ)}

open Intersection Binary

theorem extension : Extension := by
  intro n X Y sub
  obtain ⟨H,h⟩ := exists_presentation X
  obtain ⟨K,k⟩ := exists_presentation Y
  let F := (Chart.start h).build k sub
  let b : F.Bound (max (rho X) (rho Y)) := ⟨le_max_left _ _,le_max_right _ _⟩
  exact ⟨_,Frame.extends_all b⟩

theorem dot_basis {J : Type} [Fintype J] (b : Basis J ℤ (integralPoints X)) (y : Fin n → ℚ) :
    y ∈ dual X ↔ ∀ i, intVec ℚ (b i).val ⬝ᵥ y = 0 := by
  constructor
  · exact fun hy i ↦ mem_dual.mp hy _ (mem_integralPoints.mp (b i).property)
  · intro h
    apply mem_dual.mpr
    intro z hz
    rw [← display_span b] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact h i
    | zero => exact zero_dotProduct y
    | add _ _ _ _ hu hv => rw [add_dotProduct,hu,hv,add_zero]
    | smul _ _ _ hu => rw [smul_dotProduct,hu,smul_zero]

theorem prescribe {J : Type} [Fintype J] (b : Basis J ℤ (integralPoints X)) (w : J → ℤ) :
    ∃ z : Fin n → ℤ, ∀ i, (b i).val ⬝ᵥ z = w i := by
  let e := Fintype.equivFin J
  obtain ⟨a,_,B,hB⟩ := Intersection.extend (le_top : X ≤ ⊤) (b.reindex e)
  let f : Fin (Fintype.card J) ⊕ Fin a → ℤ := Sum.elim (w ∘ e.symm) (fun _ ↦ 0)
  let g := B.constr ℤ f
  let L : (Fin n → ℤ) →ₗ[ℤ] integralPoints (⊤ : Submodule ℚ (Fin n → ℚ)) :=
    (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)).codRestrict _
      (fun _ ↦ mem_integralPoints.mpr Submodule.mem_top)
  let t := g.comp L
  refine ⟨fun j ↦ t (Pi.single j 1),fun i ↦ ?_⟩
  have he : L (b i).val = B (.inl (e i)) := by
    apply Subtype.ext
    change (b i).val = _
    rw [hB,Basis.reindex_apply,Equiv.symm_apply_apply]
  calc
    _ = t (b i).val := by
      rw [dotProduct]
      have eq := congrArg t (pi_eq_sum_univ' (b i).val)
      simpa only [map_sum,map_smul,smul_eq_mul] using eq.symm
    _ = g (B (.inl (e i))) := congrArg g he
    _ = w i := by simp [g,f]

end GroupOptimization.GeneralDeltaIP.Paper.S2.ShortFlag
