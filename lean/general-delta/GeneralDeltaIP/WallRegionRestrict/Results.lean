import GeneralDeltaChallenges.WallRegionPlace

/-! # Restricting subdivided paths to a translated wall -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Function Replication Subdivision Wall

private theorem index_inj {A B : Type} (d : B → ℕ) {l : A → B} (inj : Injective l) :
    Injective (fun i : (Σ a, Fin (d (l a))) ↦ (⟨l i.1,i.2⟩ : Σ b, Fin (d b))) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  have h : l a = l b := congrArg Sigma.fst eq
  obtain rfl := inj h
  have same : i = j := eq_of_heq (Sigma.mk.inj eq).2
  rw [same]

theorem restrict : Restrict := by
  intro r s x y D p l place
  have nodes : Injective (node D p l) := place.sites.sumMap (index_inj D place.links)
  have left (i) : source (lo r) D (step D l i) =
      node D p l (source (lo s) (D ∘ l) i) := by
    obtain ⟨e,j⟩ := i
    cases j using Fin.cases <;> simp [source,step,node,place.left]
  have right (i) : target (hi r) D (step D l i) =
      node D p l (target (hi s) (D ∘ l) i) := by
    obtain ⟨e,j⟩ := i
    cases j using Fin.lastCases <;> simp [target,step,node,place.right]
  refine ⟨index_inj (fun i ↦ D i + 1) place.links,nodes,left,right,?_⟩
  have agree (u : Nodes (Site r) D → ZMod 2) :
      read (ZMod 2) (step D l) (diff (ZMod 2) (source (lo r) D) (target (hi r) D) u) =
      diff (ZMod 2) (source (lo s) (D ∘ l)) (target (hi s) (D ∘ l)) (u ∘ node D p l) := by
    funext i
    change u (target (hi r) D (step D l i)) - u (source (lo r) D (step D l i)) = _
    rw [left,right]
    rfl
  apply le_antisymm
  · rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨_,(agree u).symm⟩
  rintro _ ⟨v,rfl⟩
  let u := Function.extend (node D p l) v 0
  have eq : u ∘ node D p l = v := funext fun i ↦ nodes.extend_apply v 0 i
  exact ⟨_,⟨u,rfl⟩,by rw [agree,eq]⟩

end GroupOptimization.GeneralDeltaIP.WallRegion
