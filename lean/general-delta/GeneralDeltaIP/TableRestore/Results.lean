import GeneralDeltaChallenges.TableEdit

/-! # Rank loss and restoration of identity columns -/

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Relations Module
open scoped Classical

theorem loss_map {E I J : Type} [Fintype I] (f g : Chart I E) (r : Chart E J) :
    loss (r.comp f) (r.comp g) ≤ loss f g := by
  rw [loss,loss,← LinearMap.comp_sub,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem loss_triangle {E I : Type} [Fintype I] (f g h : Chart I E) :
    loss f h ≤ loss f g + loss g h := by
  have sub : LinearMap.range (f - h) ≤ LinearMap.range (f - g) ⊔ LinearMap.range (g - h) := by
    rintro _ ⟨x,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,?_⟩
    simp
  apply (Submodule.finrank_mono sub).trans
  exact (Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (f - g)) (LinearMap.range (g - h)))

theorem restore : Restore := by
  intro E I C _ _ p t f g id respects
  let mask : Chart E E :=
    { toFun := fun x ↦ (Set.range p)ᶜ.indicator x
      map_add' := by intro x y; funext e; by_cases he : e ∈ Set.range p <;> simp [he]
      map_smul' := by intro a x; funext e; by_cases he : e ∈ Set.range p <;> simp [he] }
  let h := f - (mask.comp f - mask.comp g)
  have fixed : Identity p h := by
    intro x i
    simp [h,mask,id x i]
  refine ⟨h,fixed,?_,?_⟩
  · intro i e diff
    by_cases he : e ∈ Set.range p
    · obtain ⟨j,rfl⟩ := he
      have ne : j ≠ i := fun eq ↦ diff (by rw [eq])
      rw [entry,fixed,Pi.single_eq_of_ne ne]
    have eq : entry h i e = entry g i e := by simp [entry,h,mask,he]
    exact eq.trans (respects i e diff)
  unfold loss h
  rw [sub_sub_cancel]
  exact loss_map f g mask

end GroupOptimization.GeneralDeltaIP.TableEdit
