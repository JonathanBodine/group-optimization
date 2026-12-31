import GeneralDeltaChallenges.BlockGood
import GeneralDeltaIP.Binary.CutOrder

/-! # Detecting a one-dimensional boundary

A linear form that vanishes on the section but not on the projection
cuts the projection down to the section. On binary words the choice of
its nonzero value is forced.
-/

namespace GroupOptimization.GeneralDeltaIP.Block

open Module Binary

theorem bitExists : BitExists := by
  classical
  intro ι _ B D one
  let A := sectionSpace B D
  let P := project B D
  have le : A ≤ P := sectionSpace_le_project B D
  have strict : ¬ P ≤ A := fun rev ↦
    one_ne_zero (one.symm.trans ((cutOrder_eq_zero_iff B D).mpr (le_antisymm le rev)))
  have ex : ∃ z ∈ dual A, z ∉ dual P := by
    by_contra! h
    exact strict ((dual_le_dual_iff A P).mp (fun _ hz ↦ h _ hz))
  obtain ⟨z,hz,ne⟩ := ex
  let r : (D → ZMod 2) →ₗ[ZMod 2] ZMod 2 := dotProductBilin (ZMod 2) (ZMod 2) z
  have ker : A = P ⊓ LinearMap.ker r := by
    apply Submodule.eq_of_le_of_finrank_le
    · refine le_inf le fun x hx ↦ LinearMap.mem_ker.mpr ?_
      exact (dotProduct_comm z x).trans (mem_dual.mp hz x hx)
    by_contra! lt
    have rank : 1 + finrank (ZMod 2) A = finrank (ZMod 2) P := by
      rw [← one]
      exact cutOrder_add_finrank_sectionSpace B D
    have full : P ⊓ LinearMap.ker r = P :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    apply ne
    refine mem_dual.mpr fun x hx ↦ ?_
    have hk : x ∈ P ⊓ LinearMap.ker r := full.symm ▸ hx
    exact (dotProduct_comm x z).trans (LinearMap.mem_ker.mp hk.2)
  refine ⟨r.comp (restrictCoords (ZMod 2) D),fun x hx ↦ ?_⟩
  change r _ = 0 ↔ _ ∈ A
  rw [ker,Submodule.mem_inf,LinearMap.mem_ker]
  exact ⟨fun h ↦ ⟨mem_project.mpr ⟨x,hx,rfl⟩,h⟩,And.right⟩

namespace GoodExpansion

variable {ι : Type} {B : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}
    {f : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2}

theorem nonloop [Fintype ι] (one : cutOrder B D = 1) (bit : Bit B D f) :
    Nonloop (B.map (label D f)) (.inr ()) := by
  have ex : ∃ x ∈ B, f x ≠ 0 := by
    by_contra! h
    have eq : sectionSpace B D = project B D := by
      apply le_antisymm (sectionSpace_le_project B D)
      rintro _ ⟨x,hx,rfl⟩
      exact (bit x hx).mp (h x hx)
    exact one_ne_zero (one.symm.trans ((cutOrder_eq_zero_iff B D).mpr eq))
  obtain ⟨x,hx,hf⟩ := ex
  have val : f x = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hf
  intro t
  refine ⟨_,⟨t • x,B.smul_mem t hx,rfl⟩,?_⟩
  change f (t • x) = t
  rw [map_smul,val,smul_eq_mul,mul_one]

end GoodExpansion

end GroupOptimization.GeneralDeltaIP.Block
