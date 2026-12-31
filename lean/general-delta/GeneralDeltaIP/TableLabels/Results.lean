import GeneralDeltaChallenges.TableLabels
import GeneralDeltaIP.TableRecovery.Results

/-! # Completing a labelled tension projection to a potential display -/

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Function Relations Replication Subdivision
open scoped Classical

theorem completion : Completion := by
  intro E I _ f inj
  let F := ↥(Set.range f)ᶜ
  let e : F ⊕ I ≃ E := (Equiv.sumComm F I).trans
    ((Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl F)).trans
      (Equiv.Set.sumCompl (Set.range f)))
  exact ⟨F,inferInstance,e,fun _ ↦ rfl⟩

theorem labelling : Labelling := by
  intro E V I _ _ _ U a z
  constructor
  · rintro ⟨F,_,e,T,faithful,_,_,eq⟩
    refine ⟨e ∘ Sum.inr,e.injective.comp Sum.inr_injective,?_⟩
    rw [← copies_comp,eq]
    exact projection a z T faithful
  rintro ⟨f,inj,eq⟩
  obtain ⟨F,_,e,labels⟩ := completion f inj
  have full : (copies U e).map (marks F I) = tension (ZMod 2) a z := by
    change copies (copies U e) Sum.inr = _
    rw [copies_comp,show e ∘ Sum.inr = f from funext labels,eq]
  obtain ⟨faithful,balanced,even,display_eq⟩ := recovery a z _ full
  exact ⟨F,inferInstance,e,_,faithful,balanced,even,display_eq.symm⟩

theorem wallData : WallData := by
  intro E _ U r
  exact exists_congr fun d ↦
    (labelling U (source (Wall.lo r) d) (target (Wall.hi r) d)).symm

end GroupOptimization.GeneralDeltaIP.PotentialTable
