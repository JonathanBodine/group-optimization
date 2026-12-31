import GeneralDeltaChallenges.RelationTypes

/-! # Thin readings after transfer

Every original group has a mark outside both sets. Such a mark stays
in that group and is absent from the changed reading, so every group
met by the changed reading is divided by it.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Block Function

namespace ThinTransfer

variable {M I : Type} {g : M → I} {i k : I} {F G : Set M}

theorem outside (surj : Surjective g) (p : proper g i F) (q : proper g k G)
    (lam : F ⊆ G ∨ G ⊆ F ∨ Disjoint F G) (ne : G ≠ fiber g i \ F) (l : I) :
    ∃ b, g b = l ∧ b ∉ F ∧ b ∉ G := by
  by_cases li : l = i
  · subst l
    obtain ⟨b,hb,nb⟩ := Set.not_subset.mp p.2.2
    by_cases ik : i = k
    · subst k
      rcases lam with sub|sub|dis
      · obtain ⟨a,ha,na⟩ := Set.not_subset.mp q.2.2
        exact ⟨a,ha,fun h ↦ na (sub h),na⟩
      · exact ⟨b,hb,nb,fun h ↦ nb (sub h)⟩
      have strict : ¬ fiber g i \ F ⊆ G := by
        intro cover
        exact ne (Set.Subset.antisymm
          (fun _ h ↦ ⟨q.2.1 h,Set.disjoint_right.mp dis h⟩) cover)
      obtain ⟨a,⟨ha,off⟩,out⟩ := Set.not_subset.mp strict
      exact ⟨a,ha,off,out⟩
    exact ⟨b,hb,nb,fun h ↦ ik ((show g b = i from hb).symm.trans (q.2.1 h))⟩
  by_cases lk : l = k
  · subst l
    obtain ⟨b,hb,nb⟩ := Set.not_subset.mp q.2.2
    exact ⟨b,hb,fun h ↦ li ((show g b = k from hb).symm.trans (p.2.1 h)),nb⟩
  obtain ⟨b,hb⟩ := surj l
  exact ⟨b,hb,fun h ↦ li (hb.symm.trans (p.2.1 h)),fun h ↦ lk (hb.symm.trans (q.2.1 h))⟩

theorem single (h : thin g F) (miss : ∀ j, ∃ b ∉ F, g b = j) :
    F = ∅ ∨ ∃ i, proper g i F := by
  rcases F.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · exact .inl empty
  have split (x) (hx : x ∈ F) : divides g F (g x) := by
    obtain ⟨b,hb,eq⟩ := miss (g x)
    exact ⟨x,hx,b,hb,rfl,eq⟩
  obtain ⟨b,hb,eq⟩ := miss (g a)
  exact .inr ⟨g a,⟨a,ha⟩,fun _ hx ↦ h _ _ (split _ hx) (split _ ha),fun sub ↦ hb (sub eq)⟩

end ThinTransfer

theorem thinTransfer : ThinTransfer := by
  intro M I g i j k F G t surj p q lam ne h
  refine ThinTransfer.single h fun l ↦ ?_
  obtain ⟨b,eq,hF,hG⟩ := ThinTransfer.outside surj p q lam ne l
  refine ⟨b,?_,(ite_eq_right hF).trans eq⟩
  unfold changeSet
  split
  · exact hG
  exact fun hit ↦ hit.elim (fun u ↦ hG u.1) (fun v ↦ hF v.1)

end GroupOptimization.GeneralDeltaIP.Relations
