import GeneralDeltaChallenges.AstraProjection
import GeneralDeltaIP.Paper2.CommonProjection
import GeneralDeltaIP.Paper2.PrimeProgram
import GeneralDeltaIP.Regularity.Closure

/-! # Lemma 2.5. Identifying the coordinate quotient and its two rank losses -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary Module Cap Saturation Paper.S2 Paper.S2.Common

variable {E : Type} (L : Submodule ℚ (E → ℚ)) (X : Set E)

private def restriction : integralPoints (L ⊔ vanishing X) →ₗ[ℤ] integralPoints (project L X) :=
  ((forget X).comp (integralPoints (L ⊔ vanishing X)).subtype).codRestrict _ (by
    intro x
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp (mem_integralPoints.mp x.2)
    refine mem_integralPoints.mpr (mem_project.mpr ⟨u, hu, ?_⟩)
    have h := congrArg (restrictCoords ℚ X) e
    rw [map_add, LinearMap.mem_ker.mp hv, add_zero] at h
    exact h)

private theorem onto : Function.Surjective (restriction L X) := by
  intro y
  obtain ⟨u,hu,he⟩ := mem_project.mp (mem_integralPoints.mp y.2)
  let z := fun i ↦ if h : i ∈ X then y.1 ⟨i,h⟩ else 0
  have h : (fun i ↦ (z i : ℚ)) - u ∈ vanishing X := by
    rw [vanishing, LinearMap.mem_ker, map_sub, he, sub_eq_zero]
    ext i
    simp [z,i.2]
  have hz : z ∈ integralPoints (L ⊔ vanishing X) :=
    mem_integralPoints.mpr (Submodule.mem_sup.mpr ⟨u, hu, _, h, by abel⟩)
  refine ⟨⟨z,hz⟩, Subtype.ext ?_⟩
  ext i
  change z i = _
  simp [z,i.2]

theorem projectionIndex_eq :
    projectionIndex L X = Common.index L (vanishing X) := by
  let q := (projected L X).mkQ.comp (restriction L X)
  have hk : LinearMap.ker q = relations L (vanishing X) := by
    unfold q
    rw [ LinearMap.ker_comp, Submodule.ker_mkQ]
    ext x
    change (forget X x.1 ∈ (integralPoints L).map (forget X)) ↔
      (x.1 ∈ integralPoints L ⊔ integralPoints (vanishing X))
    rw [Submodule.mem_map, Submodule.mem_sup]
    constructor
    · rintro ⟨u,hu,e⟩
      refine ⟨u, hu, x.1 - u, mem_integralPoints.mpr ?_, by abel⟩
      apply LinearMap.mem_ker.mpr
      ext i
      have eq : u i = x.1 i := congrFun e i
      simp [eq]
    rintro ⟨u,hu,v,hv,e⟩
    refine ⟨u,hu,?_⟩
    have hz := LinearMap.mem_ker.mp (mem_integralPoints.mp hv :
      (fun i ↦ (v i : ℚ)) ∈ LinearMap.ker (restrictCoords ℚ X))
    rw [← e, map_add]
    have zero : forget X v = 0 := by
      ext i
      exact Int.cast_injective (α := ℚ) ((congrFun hz i).trans Int.cast_zero.symm)
    rw [zero, add_zero]
  have eq := LinearMap.quotKerEquivOfSurjective q
    ((projected L X).mkQ_surjective.comp (onto L X))
  have a := Nat.card_congr eq.toEquiv
  rw [hk] at a
  exact a.symm

variable (p : ℕ) [Fact p.Prime]

theorem reduce_project : project (modP p L) X ≤ modP p (project L X) := by
  rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨forget X z, mem_integralPoints.mpr (mem_project.mpr
    ⟨_,mem_integralPoints.mp hz,rfl⟩), rfl⟩

theorem reduce_section : modP p (sectionSpace L X) ≤ sectionSpace (modP p L) X := by
  rintro x ⟨z,hz,rfl⟩
  obtain ⟨u,hu,h0,he⟩ := mem_sectionSpace.mp (mem_integralPoints.mp hz)
  let y := fun i ↦ if h : i ∈ X then z ⟨i,h⟩ else 0
  have hy : (fun i ↦ (y i : ℚ)) = u := by
    ext i
    by_cases h : i ∈ X
    · simp only [y, dite_eq_left h]
      exact (congrFun he ⟨i,h⟩).symm
    have hi : u i = 0 := congrFun h0 ⟨i,h⟩
    simp [y,h,hi]
  refine mem_sectionSpace.mpr ⟨_, ⟨y,mem_integralPoints.mpr (hy.symm ▸ hu),rfl⟩, ?_, ?_⟩
  · ext i
    have hn : i.1 ∉ X := i.2
    simp [y,hn]
  ext i
  simp [y,i.2]

private theorem balance {K : Type} [Field K] [Fintype E] (U : Submodule K (E → K)) (X : Set E) :
    finrank K (sectionSpace U Xᶜ) + finrank K (project U X) = finrank K U := by
  have h := finrank_sectionSpace_add_finrank_project U Xᶜ
  rw [compl_compl] at h
  exact h

theorem projectionAndReduction : ProjectionAndReduction := by
  refine ⟨PrimeChart.program, ?_⟩
  intro E _ L X _ _
  rw [projectionIndex_eq]
  obtain ⟨cut, rank⟩ := Common.coordinate L X
  have cap : AtMost L (rho L) := rho_le_iff.mp le_rfl
  refine ⟨cut, rho_le_iff.mpr (cap.project X), rho_le_iff.mpr (cap.sectionSpace X), ?_⟩
  intro p inst
  dsimp only
  have lp := reduce_project L X p
  have hp := Submodule.finrank_mono lp
  rw [finrank_modP] at hp
  obtain ⟨dv, -, le⟩ := rank p
  refine ⟨finrank_modP L, hp, dv, le, lp, reduce_section L Xᶜ p, ?_, ?_⟩
  · rw [finrank_modP, Nat.add_sub_of_le hp]
  rw [finrank_modP]
  have a := balance L X
  have b := balance (modP p L) X
  rw [finrank_modP] at b
  omega

end GroupOptimization.GeneralDeltaIP.Astra
