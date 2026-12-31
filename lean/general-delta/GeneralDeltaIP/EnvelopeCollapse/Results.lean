import GeneralDeltaChallenges.EnvelopeCollapse

/-! # Merging the exceptional vertices and bounding the dimension loss -/

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Module Subdivision

private theorem of_points {n m : ℕ} {a c : Fin n → Fin m}
    {U : Submodule (ZMod 2) (Fin n → ZMod 2)} (x : Fin m → ZMod 2)
    (h : ∀ v, x v ≠ 0 → diff (ZMod 2) a c (point v) ∈ U) :
    diff (ZMod 2) a c x ∈ U := by
  have expand : x = ∑ v, x v • point v := by
    funext v
    simp [Finset.sum_apply,point]
  rw [expand,map_sum]
  refine U.sum_mem fun v _ ↦ ?_
  rw [map_smul]
  by_cases hv : x v = 0
  · simp [hv]
  exact U.smul_mem _ (h v hv)

theorem collapse : Collapse := by
  intro n m a c S U good W Y
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨x ∘ merged S,rfl⟩
  · rintro _ ⟨x,rfl⟩
    let y := fun v ↦ x (merged S v) - x 0
    have shift : diff (ZMod 2) (merged S ∘ a) (merged S ∘ c) x = diff (ZMod 2) a c y := by
      funext e
      simp [diff,y]
    rw [shift]
    exact of_points y fun v hv ↦ good v fun vs ↦ hv (by simp [y,merged,vs])
  let D := Submodule.span (ZMod 2) ((fun v ↦ diff (ZMod 2) a c (point v)) '' (S : Set (Fin m)))
  have small : finrank (ZMod 2) D ≤ S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_coe_finset]
  have cover : W ≤ Y ⊔ D := by
    rintro _ ⟨x,rfl⟩
    refine of_points x fun v _ ↦ ?_
    by_cases vs : v ∈ S
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨v,vs,rfl⟩)
    have read : point v.succ ∘ merged S = point v := by
      funext u
      by_cases us : u ∈ S
      · have ne : u ≠ v := fun eq ↦ vs (eq ▸ us)
        simp [point,merged,us,ne,(Fin.succ_ne_zero v).symm]
      simp [point,merged,us]
    apply Submodule.mem_sup_left
    rw [← read]
    exact ⟨point v.succ,rfl⟩
  exact (Submodule.finrank_mono cover).trans (((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq Y D)).trans (Nat.add_le_add_left small _))

end GroupOptimization.GeneralDeltaIP.Envelope
