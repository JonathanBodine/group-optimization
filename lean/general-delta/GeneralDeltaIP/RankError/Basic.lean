import GeneralDeltaChallenges.RankError

/-! # Parametrizing the row space of an identity chart -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Matrix Module

variable {r s : ℕ} {A : Matrix (Fin r) (Fin s) (ZMod 2)}

/-- Row coefficients in the chart can be read from the left block. -/
def graphMap (A : Matrix (Fin r) (Fin s) (ZMod 2)) :
    (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin r ⊕ Fin s → ZMod 2) :=
  (fromCols (1 : Matrix (Fin r) (Fin r) (ZMod 2)) A)ᵀ.mulVecLin

theorem graphMap_apply (x : Fin r → ZMod 2) :
    graphMap A x = Sum.elim x (x ᵥ* A) := by
  rw [graphMap,mulVecLin_apply,mulVec_transpose,vecMul_fromCols,vecMul_one]

theorem graphMap_injective (A : Matrix (Fin r) (Fin s) (ZMod 2)) :
    Function.Injective (graphMap A) := by
  intro x y he
  rw [graphMap_apply,graphMap_apply] at he
  exact funext fun i ↦ congrFun he (.inl i)

theorem range_graphMap (A : Matrix (Fin r) (Fin s) (ZMod 2)) :
    LinearMap.range (graphMap A) = graph A := by
  rw [graphMap,range_mulVecLin,col_transpose,graph]

theorem mem_graph {x : Fin r ⊕ Fin s → ZMod 2} :
    x ∈ graph A ↔ x ∘ Sum.inr = (x ∘ Sum.inl) ᵥ* A := by
  rw [← range_graphMap,LinearMap.mem_range]
  constructor
  · rintro ⟨u,rfl⟩
    rw [graphMap_apply]
    rfl
  · intro he
    refine ⟨x ∘ Sum.inl,?_⟩
    rw [graphMap_apply,← he]
    funext j
    cases j <;> rfl

theorem finrank_graph (A : Matrix (Fin r) (Fin s) (ZMod 2)) :
    finrank (ZMod 2) (graph A) = r := by
  rw [← range_graphMap,LinearMap.finrank_range_of_inj (graphMap_injective A),
    finrank_pi,Fintype.card_fin]

end GroupOptimization.GeneralDeltaIP.RankError
