import GroupOptimization.DeltaModularIP.CylindricalGridsAndTransport.UniformAlternativeOverBasesHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Disk

open Module Function Filter
open scoped Classical
open PlaneWall (Sphere)

variable {U E F I J O R C : Type} {n : ℕ}

variable {G : Graph U E}

/-- Lemma 9.4 (Uniform alternative over bases). The independent rows of 𝓡 admit a linear
extension H of 𝓡ᵢ ↦ Yᵢ. All extensions agree on the unit preimages in the row space,
so each basis D gives the chart 𝓡_D⁻¹Y. At a minimal violation of the sparse bound k,
the exchanged rows have rank at most φ(k). If any basis violates the bound, every starting
chart is within rank φ(k) of a violating chart under any matching fixing the common rows.
For cyclic columns, suppose each chart has sparse distance at most k after differencing
or laminar distance at most k. Then all differenced charts have sparse distance at most k
or all original charts have laminar distance at most k + φ(k) + 1. -/
theorem uniformAlternativeOverBases (k : ℕ) :
    ∃ φ : ℕ,
      (∀ {R J I : Type} [Fintype R] [Fintype J] [Fintype I]
        (𝓡 : Matrix R J (ZMod 2)) (Y : Matrix R I (ZMod 2)),
        LinearIndependent (ZMod 2) 𝓡.row →
        ∃ H : Bits J →ₗ[ZMod 2] Bits I, (∀ i, H (𝓡 i) = Y i) ∧
          interpolation (Submodule.span (ZMod 2) (Set.range 𝓡.row)) H k φ) ∧
      (∀ {R J : Type} [Fintype R] [Fintype J] {n : ℕ}
        (𝓡 : Matrix R J (ZMod 2)) (Y : Matrix R (Fin n) (ZMod 2)),
        LinearIndependent (ZMod 2) 𝓡.row →
        ∃ H : Bits J →ₗ[ZMod 2] Bits (Fin n), (∀ i, H (𝓡 i) = Y i) ∧
          uniform (Submodule.span (ZMod 2) (Set.range 𝓡.row)) H k φ) := by
  obtain ⟨φ,h₁,h₂⟩ := uniformAlternativeOverBases_aux_all k
  have extend {R J I : Type} [Fintype R] [Fintype J] [Fintype I]
      (A : Matrix R J (ZMod 2)) (Y : Matrix R I (ZMod 2))
      (ind : LinearIndependent (ZMod 2) A.row) :
      ∃ H : Bits J →ₗ[ZMod 2] Bits I, ∀ i, H (A i) = Y i := by
    classical
    obtain ⟨L,inv⟩ := A.vecMulLinear.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (show Function.Injective A.vecMulLinear from
        Matrix.vecMul_injective_iff.mpr ind))
    let H := Y.vecMulLinear.comp L
    have fit (z) : H (Matrix.vecMul z A) = Matrix.vecMul z Y := by
      change Y.vecMulLinear ((L.comp A.vecMulLinear) z) = _
      rw [inv]
      rfl
    exact ⟨H,fun i ↦ by simpa only [Matrix.single_one_vecMul,Matrix.row] using fit (Pi.single i 1)⟩
  refine ⟨φ,?_,?_⟩
  · intro R J I _ _ _ A Y ind
    obtain ⟨H,fit⟩ := extend A Y ind
    exact ⟨H,fit,h₁ A Y H ind fit⟩
  intro R J _ _ n A Y ind
  obtain ⟨H,fit⟩ := extend A Y ind
  exact ⟨H,fit,h₂ A Y H ind fit⟩

end GroupOptimization.DeltaModularIP.Disk
end
