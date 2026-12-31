import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coordinate spaces for binary distance and cut order

These are the operations used in the opening of fact a590f58fcafc01a3.
The binary case takes `K = ZMod 2`. Keeping the field implicit also lets us
state compatibility with rational perpendiculars and coordinate minors.
-/

set_option autoImplicit false

open Module

namespace GroupOptimization.GeneralDeltaIP.Binary

variable {K ι : Type} [Field K]

/-- The larger of the two codimensions of the intersection. We allow any
ambient vector space to also cover Cartesian products of coordinate spaces. -/
noncomputable def distance {E : Type} [AddCommGroup E] [Module K E]
    (U V : Submodule K E) : ℕ :=
  max (finrank K U) (finrank K V) - finrank K ↥(U ⊓ V)

/-- The annihilator for the ordinary dot product, also in characteristic two. -/
noncomputable def dual [Fintype ι] (U : Submodule K (ι → K)) : Submodule K (ι → K) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin K K) U

/-- Restrict a word to the surviving coordinates. -/
def restrictCoords (K : Type) [Field K] (S : Set ι) : (ι → K) →ₗ[K] (S → K) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projection forgets all coordinates off `S`. -/
def project (U : Submodule K (ι → K)) (S : Set ι) : Submodule K (S → K) :=
  U.map (restrictCoords K S)

/-- Section first pins every coordinate off `S` to zero, then forgets them. -/
def sectionSpace (U : Submodule K (ι → K)) (S : Set ι) : Submodule K (S → K) :=
  project (U ⊓ LinearMap.ker (restrictCoords K Sᶜ)) S

/-- The cut order counts the dimensions shared by the two shores. -/
noncomputable def cutOrder (U : Submodule K (ι → K)) (S : Set ι) : ℕ :=
  finrank K (project U S) + finrank K (project U Sᶜ) - finrank K U

end GroupOptimization.GeneralDeltaIP.Binary
