import GeneralDeltaChallenges.TableChart
import GeneralDeltaIP.TablePool.Results
import GeneralDeltaIP.TableEdit.Results
import GeneralDeltaIP.WingCost.Basic

/-! # Extending a normalized chart on the pool to all coordinates -/

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Binary Relations TableCut
open scoped Classical

theorem chartCost : ChartCost := by
  intro E I J _ _ _ f p P S T R m s id sub fam
  let X := pool P S T R s
  let u := (mask X).comp f
  have pivots (i) : p i ∈ X := .inl (sub (Set.mem_range_self i))
  have agree (x) (e) (he : e ∈ X) : u x e = f x e := Set.indicator_of_mem he _
  have fixed : Identity p u := fun x i ↦ (agree x _ (pivots i)).trans (id x i)
  have eq : Block.keep (LinearMap.range f) X = LinearMap.range u := by
    ext x
    rw [Wing.mem_keep_iff]
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,rfl⟩
  obtain ⟨W,cost,t,groups,rest,closed⟩ := TableCut.split _ _ _ _ _ _ _ fam
  rw [eq] at cost
  obtain ⟨v,identity,obey,bound⟩ := normalize p t u W fixed closed
  let g := f - (u - v)
  have same (x) (e) (he : e ∈ X) : g x e = v x e := by simp [g,agree x e he]
  refine ⟨t,g,groups,rest,fun x i ↦ (same x _ (pivots i)).trans (identity x i),?_,?_⟩
  · have loss_eq : loss f g = loss u v := by
      unfold loss g
      rw [sub_sub_cancel]
    rw [loss_eq]
    omega
  exact fun i e he diff ↦ (same _ e he).trans (obey i e diff)

theorem spaceCost : SpaceCost := by
  intro E I _ _ f g
  let A := LinearMap.range f
  let B := LinearMap.range g
  let D := LinearMap.range (f - g)
  have left : A ⊔ B ≤ A ⊔ D := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,D.neg_mem ⟨x,rfl⟩,by simp⟩
  have right : A ⊔ B ≤ D ⊔ B := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,by simp⟩
  have := Submodule.finrank_mono left
  have := Submodule.finrank_mono right
  have := Submodule.finrank_sup_add_finrank_inf_eq A D
  have := Submodule.finrank_sup_add_finrank_inf_eq D B
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  change distance A B ≤ Module.finrank (ZMod 2) D
  unfold distance
  omega

end GroupOptimization.GeneralDeltaIP.TableEdit
