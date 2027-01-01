import GeneralDeltaChallenges.Paper3Boundary
import GeneralDeltaIP.RepairRows.Results
import GeneralDeltaIP.LinkedBoundary.Results

/-!
# Solving the unpinned coordinates on a column basis
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Boundary

open PairRepair Interpolation Matrix SquareTest CyclicTest WallGraph

variable {I J E L V F M N : Type} {m n d k c h t : ℕ}

open Finset LinkedTest

theorem solve [Fintype E] [Fintype L] [Fintype I]
    {R : Matrix L E (ZMod 2)} {H : Matrix L I (ZMod 2)}
    {Y : Bits E →ₗ[ZMod 2] Bits I} {B : Set E} {v : E → Bits E}
    (ys : Y.comp R.vecMulLinear = H.vecMulLinear)
    (coord : IdentityRows (LinearMap.range R.vecMulLinear) B v)
    {w : Bits E} (pins : ∀ i ∉ B, w i = 0) (u : Bits I) :
    R *ᵥ w = H *ᵥ u ↔ ∀ i ∈ B, w i = Y (v i) ⬝ᵥ u := by
  have linear (x : Bits L) : Y (R.vecMulLinear x) = H.vecMulLinear x :=
    DFunLike.congr_fun ys x
  have unit (i : E) (hi : i ∈ B) : v i ⬝ᵥ w = w i := by
    rw [dotProduct,sum_eq_single_of_mem i (mem_univ _),(coord.2 i hi).2 i hi,
      ite_eq_left rfl,one_mul]
    intro j _ ne
    by_cases hj : j ∈ B
    · rw [(coord.2 i hi).2 j hj,ite_eq_right ne,zero_mul]
    rw [pins j hj,mul_zero]
  constructor
  · intro eq i hi
    obtain ⟨x,hx⟩ := (coord.2 i hi).1
    rw [← unit i hi,← hx,linear,vecMulLinear_apply,vecMulLinear_apply,
      ← Matrix.dotProduct_mulVec,eq,Matrix.dotProduct_mulVec]
  intro eq
  have test (z : Bits E) (hz : z ∈ LinearMap.range R.vecMulLinear) :
      z ⬝ᵥ w = Y z ⬝ᵥ u := by
    have mem : z ∈ rows v B := by
      rw [(rowsSection _ _ _ coord B Set.Subset.rfl).1]
      exact mem_cut.mpr ⟨hz,fun _ hi ↦ (hi.2 hi.1).elim⟩
    clear hz
    induction mem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,hi,rfl⟩ := hz
      exact (unit i hi).trans (eq i hi)
    | zero => simp
    | add _ _ _ _ ih jh => rw [map_add,add_dotProduct,add_dotProduct,ih,jh]
    | smul _ _ _ ih => rw [map_smul,smul_dotProduct,smul_dotProduct,ih]
  funext i
  let x : Bits L := Pi.single i 1
  have enough := test (R.vecMulLinear x) ⟨x,rfl⟩
  rw [linear,vecMulLinear_apply,vecMulLinear_apply,← Matrix.dotProduct_mulVec,
    ← Matrix.dotProduct_mulVec] at enough
  simpa only [x,single_dotProduct,one_mul] using enough

/-- Contracting a gap makes its difference zero. At each retained
gap the difference is exactly that on the corresponding perimeter edge. -/
theorem retained {j : Rim m ↪o Fin (d+1)} {q : Fin (d+1) → Rim m}
    (grp : Exterior.groups (m := 4*m+3) j q) (f : Bits (Fin (d+1)))
    (y : Bits (Grid.Vertex (m+1))) :
    f ⬝ᵥ cyclic d (edges y ∘ q) =
      (f ∘ j) ⬝ᵥ (Grid.difference (m+1) y ∘ rimEdge) := by
  rw [← traceBoundary y,dotProduct,dotProduct]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image j))]
  · rw [Finset.sum_image j.injective.injOn]
    apply Finset.sum_congr rfl
    intro i _
    change f (j i) * (edges y i + edges y (after (4*m+3) i)) =
      f (j i) * (edges y (q (j i)) + edges y (q (after d (j i))))
    rw [(grp.1 i).1,(grp.1 i).2]
  · intro i _ hi
    have off : i ∉ Set.range j := fun ⟨v,hv⟩ ↦ hi (mem_image.mpr ⟨v,mem_univ _,hv⟩)
    change f i * (edges y (q i) + edges y (q (after d i))) = 0
    rw [grp.2 _ off,CharTwo.add_self_eq_zero,mul_zero]

end Boundary

end GroupOptimization.GeneralDeltaIP.Paper.S3
