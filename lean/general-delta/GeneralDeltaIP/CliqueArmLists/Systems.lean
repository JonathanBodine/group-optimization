import GeneralDeltaChallenges.CliqueExclusion
import GeneralDeltaIP.CliqueScalarGraph.Results
import GeneralDeltaIP.CliqueWireTriple.Local

/-! # Scalar systems on all tag fibers -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function

variable {E M : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}

theorem boundary_fiber {i : E} (active : (boundary A tag f i).Nonempty) :
    (tag ⁻¹' {i}).Nonempty := by
  obtain ⟨u,_,⟨x,hx,rfl⟩,nz⟩ := active
  have ne : x ≠ 0 := by
    intro eq
    rw [eq,map_zero] at nz
    exact nz rfl
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  exact ⟨j,(Pair.mem_onSet.mp hx).2 hj⟩

variable [Fintype E] [Fintype M]

theorem SplitDisplay.boundary_small (disp : SplitDisplay U Q l tag A W f g) (i : E) :
    (boundary A tag f i).ncard ≤ 3 := by
  rcases (boundary A tag f i).eq_empty_or_nonempty with empty | hit
  · simp [empty]
  exact (disp.local_data i (boundary_fiber hit)).2.1

theorem scalarSystems : ScalarSystems := by
  intro E M _ _ k l U A W Q tag f g disp β
  have each (i : E) : ∃ (σ : Bits M) (F : Set M), F ⊆ boundary A tag f i ∧
      (∀ u ∈ boundary A tag f i, ∀ v ∈ boundary A tag f i, u ≠ v → ∀ b,
        Carries (privateSpace A tag i) f ((LinearMap.proj β).comp g) u v b ↔
          b = σ u + σ v ∨ u ∈ F ∨ v ∈ F) ∧
      ((boundary A tag f i).Nonempty → F = ∅ →
        ∀ x ∈ privateSpace A tag i, g x β = f x ⬝ᵥ σ) := by
    rcases (boundary A tag f i).eq_empty_or_nonempty with empty | hit
    · exact ⟨0,∅,Set.empty_subset _,fun _ hu ↦ (empty.subset hu).elim,
        fun ⟨_,hu⟩ ↦ (empty.subset hu).elim⟩
    obtain ⟨comp,small,even⟩ := disp.local_data i (boundary_fiber hit)
    exact scalarGraph A _ comp f ((LinearMap.proj β).comp g) even small
  choose σ F spec using each
  exact ⟨σ,F,fun i ↦ (spec i).1,fun i ↦ (spec i).2.1,fun i ↦ (spec i).2.2⟩

end GroupOptimization.GeneralDeltaIP.Clique
