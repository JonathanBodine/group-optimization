import GeneralDeltaIP.Paper2.CommonCoordinate
import GeneralDeltaIP.Cap.Descent
import GeneralDeltaIP.Binary.Projection
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.Classes

/-! # A divisor of all section–projection pivot determinants -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

variable {ι : Type} {L R : Submodule ℚ (ι → ℚ)}
open Intersection

theorem divides_order {A : Type} [AddCommGroup A] (f : integralPoints (L ⊔ R) →+ A)
    (h : ∀ x, f x = 0 → x ∈ relations L R) : index L R ∣ Nat.card A := by
  have hk : f.ker ≤ (relations L R).toAddSubgroup := fun x hx ↦ h x hx
  have d := AddSubgroup.index_dvd_of_le hk
  rw [AddSubgroup.index_eq_card,AddSubgroup.index_ker] at d
  exact d.trans (AddSubgroup.card_dvd_of_injective f.range.subtype Subtype.val_injective)

variable [Fintype ι] {r p q : ℕ}

theorem injective_pivot {U : Submodule ℚ (ι → ℚ)} {B : Matrix (Fin p) ι ℤ}
    (hb : Presents B U) {I : Fin p → ι} (ne : normalized B I ≠ 0)
    {x : ι → ℚ} (hx : x ∈ U) (hz : ∀ i, x (I i) = 0) : x = 0 := by
  have hn := (normalized_ne_zero_iff B I).mp ne
  rw [magnitude,Int.natAbs_ne_zero,← Int.cast_ne_zero (α := ℚ),Int.cast_det] at hn
  let P := (overQ B).submatrix id I
  have inv : P * P⁻¹ = 1 := mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hn)
  rw [← hb.2,rowSpace_eq_range] at hx
  obtain ⟨w,rfl⟩ := hx
  rw [mulVecLin_apply,mulVec_transpose] at hz ⊢
  have e : w ᵥ* P = 0 := funext hz
  have hw : w = 0 := by
    have h := congrArg (· ᵥ* P⁻¹) e
    rwa [vecMul_vecMul,inv,vecMul_one,zero_vecMul] at h
  rw [hw,zero_vecMul]

theorem restrict_sum {X : Set ι} {v : ι → ℚ} (hv : v ∈ L ⊔ vanishing X) :
    restrictCoords ℚ X v ∈ project L X := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  exact ⟨x,hx,by rw [map_add, LinearMap.mem_ker.mp hy,add_zero]⟩

theorem row_mem (b : Basis (Fin r) ℤ (integralPoints L)) (v : Fin r → ℤ) :
    v ᵥ* rows b ∈ integralPoints L := by
  rw [vecMul_eq_sum]
  exact Submodule.sum_mem _ fun i _ ↦ (integralPoints L).smul_mem _ (b i).property

theorem pivot_divisor {X : Set ι} [Fintype X] (b : Basis (Fin r) ℤ (integralPoints L))
    {B : Matrix (Fin p) X ℤ} (hb : Presents B (project L X))
    (I : Fin p → X) (K : Fin r → ι) (inc : ∀ i, ∃ j, K j = (I i).val)
    (nz : normalized B I ≠ 0) : index L (vanishing X) ∣ magnitude (rows b) K := by
  let M := ((rows b).submatrix id K)ᵀ
  have e : magnitude (rows b) K = M.det.natAbs := by unfold magnitude M; rw [det_transpose]
  rw [e]
  by_cases z : M.det = 0
  · simp [z]
  let g : Fin r → ZMod 1 := 0
  have hc : Nat.card (IP.Lattice.Label M g) = M.det.natAbs := by
    rw [IP.Lattice.card _ _ z,Nat.card_unique,mul_one]
  let read : integralPoints (L ⊔ vanishing X) →+ (Fin r → ℤ) :=
    { toFun := fun x ↦ x.val ∘ K, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  rw [← hc]
  apply divides_order ((IP.Lattice.read M g).comp read)
  intro x hx
  obtain ⟨v,_,hv⟩ := (IP.Lattice.read_zero_iff M g _).mp hx
  let y := v ᵥ* rows b
  have hy := row_mem b v
  have hh : ∀ i, y (K i) = x.val (K i) := by
    unfold M at hv
    rw [mulVec_transpose] at hv
    exact fun i ↦ congrFun hv i
  have mem : x.val - y ∈ integralPoints (L ⊔ vanishing X) :=
    Submodule.sub_mem _ x.property (points_le le_sup_left hy)
  have he := restrict_sum (L := L) (X := X) (mem_integralPoints.mp mem)
  refine Submodule.mem_sup.mpr ⟨y,hy,x.val-y,?_,add_sub_cancel ..⟩
  apply mem_integralPoints.mpr
  apply LinearMap.mem_ker.mpr
  apply injective_pivot hb nz he
  intro i
  obtain ⟨j,hj⟩ := inc i
  change (((x.val - y) (I i) : ℤ) : ℚ) = 0
  rw [← hj,Pi.sub_apply,hh,sub_self,Int.cast_zero]

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
