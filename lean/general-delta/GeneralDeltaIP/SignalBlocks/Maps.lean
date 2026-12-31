import GeneralDeltaChallenges.RelationBlocks
import GeneralDeltaIP.GroupLiteral.Basic

/-! # Weight bounds for block sums and a linear section -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Function
open scoped Classical

variable {M J : Type} [Fintype M] {P : J → Set M}

theorem Blocks.weight (blocks : Blocks P) (z : Bits M) : wt (sums P z) ≤ wt z := by
  have witness (j : support (sums P z)) : ∃ a ∈ P j.val, z a ≠ 0 := by
    by_contra! zero
    apply j.property
    change (∑ a ∈ (P j.val).toFinset, z a) = 0
    exact sum_eq_zero fun a ha ↦ zero a (Set.mem_toFinset.mp ha)
  choose a inside nz using witness
  let f (j : support (sums P z)) : support z := ⟨a j,nz j⟩
  have inj : Injective f := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (blocks.2 _ _ ne) (inside i)
      ((show a i = a j from congrArg Subtype.val eq).symm ▸ inside j)
  unfold wt
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective f inj

theorem Blocks.section_map [Fintype J] (blocks : Blocks P) :
    ∃ g : Bits J →ₗ[ZMod 2] Bits M, (∀ z, sums P (g z) = z) ∧ ∀ z, wt (g z) ≤ wt z := by
  choose r hr using blocks.1
  let g : Bits J →ₗ[ZMod 2] Bits M :=
    { toFun := fun z ↦ ∑ j, Pi.single (r j) (z j)
      map_add' := by
        intro z w
        simp [Pi.single_add,sum_add_distrib]
      map_smul' := by
        intro t z
        simp only [Pi.smul_apply,Finset.smul_sum,Pi.single_smul,RingHom.id_apply] }
  have eq (z : Bits J) : g z = ∑ j, Pi.single (r j) (z j) := rfl
  refine ⟨g,?_,?_⟩
  · intro z
    funext j
    change parity (P j) (g z) = z j
    rw [eq,map_sum,sum_eq_single j]
    · rw [parity_single,ite_eq_left (hr j)]
    · intro k _ ne
      rw [parity_single,ite_eq_right (Set.disjoint_left.mp (blocks.2 k j ne) (hr k))]
    simp
  intro z
  have sub : support (g z) ⊆ r '' support z := by
    intro a ha
    by_contra miss
    apply ha
    rw [eq,Finset.sum_apply]
    refine sum_eq_zero fun j _ ↦ ?_
    by_cases h : z j = 0
    · simp [h]
    exact Pi.single_eq_of_ne (fun e ↦ miss ⟨j,h,e.symm⟩) _
  exact (Set.ncard_le_ncard sub).trans Set.ncard_image_le

end GroupOptimization.GeneralDeltaIP.Relations
