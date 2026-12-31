import GeneralDeltaIP.PruneCorrect.Flexible

/-! # Recovering the pinned image with one test left out -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Prune

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Triangular Block

variable {E M I J : Type} {r k n m : ℕ}
    {U : Space E} {V : Space M} {W D S P : Set E}
    {A : Matrix (Fin r) E ℤ} {x y : Bits E} {t : Bits (Fin r)}

variable [Fintype E] {T : Set E}

theorem Pivot.restore (h : Pivot A W D x t) (off : Set.EqOn (cocycle A t) 0 T) :
    project (center (Binary.rowSpace A) D) T = project (center (Binary.rowSpace A) W) T := by
  obtain ⟨_,_,_,ne,dw,_,pin,all⟩ := h
  apply le_antisymm
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
    obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
    obtain ⟨u,rfl⟩ := Triangular.mem_rowSpace_iff.mp mem
    have kill : Set.EqOn (cocycle A u) 0 D := fun _ hi ↦ zero _ hi
    by_cases hit : pairing A x u = 0
    · exact mem_project.mpr ⟨_,Wing.mem_center_iff.mpr
        ⟨mem,fun _ hi ↦ all _ kill hit hi⟩,rfl⟩
    have sum : cocycle A (u+t) = cocycle A u + cocycle A t := add_vecMul _ _ _
    have dead : Set.EqOn (cocycle A (u+t)) 0 D := by
      intro i hi
      rw [sum,Pi.add_apply,kill hi,pin hi,Pi.zero_apply,zero_add]
    have val : pairing A x (u+t) = 0 := by
      rw [pairing_add_right]
      exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a+b = 0) _ _ hit ne
    refine mem_project.mpr ⟨_,Wing.mem_center_iff.mpr
      ⟨cocycle_mem A (u+t),fun _ hi ↦ all _ dead val hi⟩,?_⟩
    funext i
    change cocycle A (u+t) i.val = cocycle A u i.val
    rw [sum,Pi.add_apply,off i.property,Pi.zero_apply,add_zero]
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_project.mp hz
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hy
  exact mem_project.mpr ⟨y,Wing.mem_center_iff.mpr ⟨mem,fun _ hi ↦ zero _ (dw hi)⟩,rfl⟩

end GroupOptimization.GeneralDeltaIP.Prune
