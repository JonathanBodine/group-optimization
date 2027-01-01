import GeneralDeltaIP.Paper3.CliqueBound
import GeneralDeltaIP.CellGraph.Graphic

/-!
# The regular-distance consequence of a low-rank column correction
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Kp

variable {E M : Type} [Fintype E] [Fintype M]

open Matrix

theorem dual_eq_kernel {U : Space E} {A : Mat M E} (shows : Shows U A) :
    dual U = LinearMap.ker A.mulVecLin := by
  ext x
  rw [mem_dual,LinearMap.mem_ker,mulVecLin_apply]
  constructor
  · intro h
    apply dotProduct_eq_zero
    intro u
    rw [dotProduct_comm, dotProduct_mulVec]
    exact h _ ((shows _).mpr ⟨u,fun _ ↦ rfl⟩)
  intro h y hy
  obtain ⟨u,eq⟩ := (shows _).mp hy
  rw [show y = u ᵥ* A from funext eq,← dotProduct_mulVec,h,dotProduct_zero]

theorem nullity_estimate (L T : Bits E →ₗ[ZMod 2] Bits M)
    (W : Space M) (cover : ∀ v, L v + T v ∈ W) :
    finrank (ZMod 2) (LinearMap.ker L) ≤
      finrank (ZMod 2) ↥(LinearMap.ker L ⊓ LinearMap.ker T) + finrank (ZMod 2) W := by
  have le : (LinearMap.ker L).map T ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    simpa [LinearMap.mem_ker.mp hx] using cover x
  have := Submodule.finrank_mono le
  have dim := finrank_map_add_finrank_inf_ker (LinearMap.ker L) T
  omega

theorem regular_bound {U : Space E} {A : Mat M E} {d : ℕ}
    (shows : Shows U A) (correct : Covered A (fun _ ↦ True) d) :
    regularDistance U ≤ d := by
  obtain ⟨W,hr,h⟩ := correct
  choose w hw small using fun e ↦ h e trivial
  let B : Mat M E := Matrix.of fun i e ↦ A i e + w e i
  have col (e : E) : B.col e = A.col e + w e := rfl
  have regular : Regular (LinearMap.ker B.mulVecLin) := by
    apply Pair.graphicKernel
    intro e
    rw [mulVecLin_apply,mulVec_single_one,col,Nat.card_coe_set_eq]
    exact small e
  have cover (v : Bits E) : A.mulVecLin v + B.mulVecLin v ∈ W := by
    rw [← basis_sum v,map_sum,map_sum,← Finset.sum_add_distrib]
    apply W.sum_mem
    intro i _
    rw [map_smul,map_smul,← smul_add,mulVecLin_apply,mulVecLin_apply,mulVec_single_one,
      mulVec_single_one,col,← add_assoc,twice,zero_add]
    exact W.smul_mem _ (hw i)
  have h1 := nullity_estimate _ _ _ cover
  have h2 := nullity_estimate B.mulVecLin A.mulVecLin W
    (fun v ↦ by rw [add_comm]; exact cover v)
  rw [inf_comm] at h2
  refine regularDistance_le_iff.mpr ⟨_,regular.dual,?_⟩
  rw [← distance_dual,dual_dual,dual_eq_kernel shows]
  unfold distance
  rw [Nat.sub_le_iff_le_add,add_comm]
  exact max_le (h1.trans (Nat.add_le_add_left hr _)) (h2.trans (Nat.add_le_add_left hr _))

end Kp

end GroupOptimization.GeneralDeltaIP.Paper.S3
