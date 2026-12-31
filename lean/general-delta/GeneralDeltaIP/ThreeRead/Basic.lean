import GeneralDeltaChallenges.ThreeRead
import GeneralDeltaIP.Binary.Duality

/-! # Repeated indices in the additive test include the zero test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

variable {N m r p h k q : ℕ}

theorem mem_relation (U : Submodule ℚ (Fin N → ℚ)) (i j k : Fin N) :
    relation i j k ∈ dual U ↔ ∀ u ∈ U, u i + u j = u k := by
  simp only [mem_dual,relation,dotProduct_sub,dotProduct_add,dotProduct_single,mul_one,
    sub_eq_zero]

theorem detect : Detect := by
  intro N L U
  constructor
  · rintro h _ ⟨mem,i,j,k,rfl⟩
    exact (mem_relation U i j k).mpr (h i j k ((mem_relation L i j k).mp mem))
  intro h i j k f
  exact (mem_relation U i j k).mp (h _ ⟨(mem_relation L i j k).mpr f,i,j,k,rfl⟩)

theorem respects.zero {E : Type} {U V : Submodule ℚ (E → ℚ)} (h : respects U V) (i : E)
    (off : ∀ u ∈ U, u i = 0) : ∀ v ∈ V, v i = 0 := by
  intro v hv
  have eq := h i i i (fun u hu ↦ by simp [off u hu]) v hv
  exact add_left_cancel (eq.trans (add_zero _).symm)

end GroupOptimization.GeneralDeltaIP.ThreeRead
