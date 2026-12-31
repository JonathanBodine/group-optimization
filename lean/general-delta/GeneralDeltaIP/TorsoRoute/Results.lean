import GeneralDeltaChallenges.TorsoRoute
import GeneralDeltaIP.TorsoPatch.Results
import GeneralDeltaIP.TorsoCore.Results
import GeneralDeltaIP.TorsoCompass.Results
import GeneralDeltaIP.RingsRoute.Results
import GeneralDeltaIP.SceneWidth.Results
import GeneralDeltaIP.WallGraphFirst.Results
import GeneralDeltaIP.DeviceOrdinary.Results

/-! # From either configuration in the retained graph to a wide cut -/

namespace GroupOptimization.GeneralDeltaIP.Torso

open Scenery WallGraph

theorem deliver : Deliver := by
  intro E V finE _ _ G o p Z N k core config
  rcases config with ⟨S,wide,levels⟩ | ⟨U,sub,clean,disk⟩
  · exact ⟨E,finE,G,S,Device.ordinary (total G),wide,Or.inr levels⟩
  have inside : vertices G.a G.b (ordinary G o) ⊆ {o}ᶜ := by
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.2.1
    exact he.2.2
  obtain ⟨I,finI,F,comp,rim,agrees⟩ := patch G (ordinary G o) {o}ᶜ Z U
    Set.inter_subset_left inside sub core.small clean
  have dis : Disjoint U F.rim := by
    rw [rim]
    exact clean.1.mono_right Set.subset_union_left
  obtain ⟨S,wide,placed⟩ := disk F dis agrees
  exact ⟨I,finI,F,S,comp,wide,Or.inl placed⟩

theorem place : Place := by
  intro config N h _
  obtain ⟨r,find⟩ := config N (6 * h + 1)
  refine ⟨r,?_⟩
  intro E _ U display
  obtain ⟨V,finV,nontriv,G,o,d,W,p,rfl,tall,data⟩ := obtainCompass U r display
  obtain ⟨Z,core⟩ := extract data
  obtain ⟨I,finI,F,S,comp,⟨⟨L,left⟩,⟨R,right⟩⟩,placed⟩ :=
    deliver G o p Z N (6 * h + 1) core (find tall data Z core)
  refine ⟨I,finI,total F,S,comp,?_,?_,placed⟩
  · have := gridWide F S L left
    omega
  have := gridWide F Sᶜ R right
  omega

theorem toDistance : Distance :=
  fun config ↦ WallGraph.toDistance (Rings.second (place config))

theorem toMain : Main :=
  fun config ↦ Rings.toMain (place config)

end GroupOptimization.GeneralDeltaIP.Torso
