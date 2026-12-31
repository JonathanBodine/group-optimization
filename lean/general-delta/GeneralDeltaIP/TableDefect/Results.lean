import GeneralDeltaChallenges.TableEdit

/-! # Rank loss of a section on the identity columns

The difference takes values in the sum of the two spaces and meets
their intersection trivially. Its rank is therefore bounded by the sum
of the two codimensions of the intersection.
-/

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Binary Replication

theorem defect : Defect := by
  rintro E I _ _ p f g W identity ⟨into,inverse⟩
  have back (x) : read (ZMod 2) p (f x) = x := funext (identity x)
  have trivial : LinearMap.range (f - g) ⊓ (LinearMap.range f ⊓ W) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,⟨y,eq⟩,mem⟩
    change f x - g x ∈ W at mem
    have inside : f x ∈ W := by simpa using W.add_mem mem (into x)
    have same := inverse _ inside
    rw [back] at same
    have zero := congrArg (read (ZMod 2) p) eq
    rw [LinearMap.sub_apply,map_sub,back,back,same,sub_self] at zero
    rw [Submodule.mem_bot,← eq,zero,map_zero]
  have sub : LinearMap.range (f - g) ⊔ (LinearMap.range f ⊓ W) ≤ LinearMap.range f ⊔ W := by
    refine sup_le ?_ (inf_le_left.trans le_sup_left)
    rintro _ ⟨x,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨x,rfl⟩)
      (Submodule.mem_sup_right (into x))
  have bound := Submodule.finrank_mono sub
  have split := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (f - g))
    (LinearMap.range f ⊓ W)
  rw [trivial,finrank_bot] at split
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) W
  unfold loss distance
  omega

end GroupOptimization.GeneralDeltaIP.TableEdit
