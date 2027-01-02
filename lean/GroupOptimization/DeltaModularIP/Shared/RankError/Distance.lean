import GroupOptimization.DeltaModularIP.Shared.Binary.LinearWidth

/-! # Binary rank error versus distance to regularity

The structural comparison. A comparison space may
have any dimension. The rank-error witness must have the same dimensions
as the input matrix. No algorithm for finding either witness is specified.
-/

set_option autoImplicit false

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RankError

open Binary Matrix

variable {r s : ℕ}

/-- The binary row space of the identity chart with right block `A`. -/
def graph (A : Matrix (Fin r) (Fin s) (ZMod 2)) :
    Submodule (ZMod 2) (Fin r ⊕ Fin s → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fromCols (1 : Matrix (Fin r) (Fin r) (ZMod 2)) A).row)

end GroupOptimization.DeltaModularIP.Shared.RankError

end

/-! # Parametrizing the row space of an identity chart -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.RankError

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

end GroupOptimization.DeltaModularIP.Shared.RankError

/-! # The graph of a TU matrix and the minimum rank error -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.RankError

open Matrix Binary

variable {r s : ℕ} {T : Matrix (Fin r) (Fin s) ℤ}

/-- Adjoining the identity gives a TU representative of the graph. -/
theorem regular_graph (hT : T.IsTotallyUnimodular) :
    Regular (graph (T.map (Int.castRingHom (ZMod 2)))) := by
  refine ⟨r,fromCols (1 : Matrix (Fin r) (Fin r) ℤ) T,hT.one_fromCols T,?_⟩
  have he : (fromCols (1 : Matrix (Fin r) (Fin r) ℤ) T).map (Int.castRingHom (ZMod 2)) =
      fromCols (1 : Matrix (Fin r) (Fin r) (ZMod 2)) (T.map (Int.castRingHom (ZMod 2))) := by
    ext i j
    cases j <;> simp [Matrix.one_apply]
  rw [rowSpace,he,graph]


end GroupOptimization.DeltaModularIP.Shared.RankError

/-! # Graph distance is the rank of the difference

Two identity charts agree exactly on the left kernel of the difference.
Rank–nullity gives the distance formula and one direction of the rank-error comparison.
-/

set_option autoImplicit false


/-! # Uniform rank error in binary charts of capped rational spaces

The comparison gives an equivalent formulation of
bounded distance at each cap. This statement concerns existence only.
-/

set_option autoImplicit false

