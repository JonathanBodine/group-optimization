import GeneralDeltaChallenges.SignedExtension
import GroupOptimization.GroupConstrainedIP.SignedDecomposition

/-! # Reusing the signed decomposition theorem of Paper II -/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain Matrix GroupConstrainedIP

theorem signedModels : SignedModels := by
  intro N h T hn tu
  obtain ⟨_,_,_,_,trees⟩ := signedDecomposition
  obtain ⟨b,k,S,_,_,_,_,_,_,_,valid,hz,hr⟩ := trees h N T hn tu
  exact ⟨b,k,S,valid,hz,hr⟩

variable {N h b k : ℕ} {T : Matrix (Fin h) (Fin N) ℤ} {S : SignedTree N b k}

theorem SignedModel.real_image (s : SignedModel T S) (z : Fin N → ℝ) :
    realMatrix T *ᵥ z = 0 ↔
      ∃ x : Coordinates N k → ℝ, Joint S univ x ∧ x ∘ Sum.inl = z := by
  rw [s.real]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨Sum.elim z (Function.uncurry q),?_,rfl⟩
    intro u _
    obtain ⟨y,hk,hy,matchTrace⟩ := hq u
    exact ⟨y,hk,hy,fun j hj i ↦ congrFun (matchTrace j hj) i⟩
  rintro ⟨x,hx,rfl⟩
  refine ⟨fun j i ↦ x (.inr (j,i)),?_⟩
  intro u
  obtain ⟨y,hk,hy,matchTrace⟩ := hx u (mem_univ _)
  exact ⟨y,hk,hy,fun j hj ↦ funext (matchTrace j hj)⟩

end GroupOptimization.GeneralDeltaIP.Packing
