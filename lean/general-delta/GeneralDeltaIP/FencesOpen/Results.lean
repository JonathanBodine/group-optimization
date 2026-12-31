import GeneralDeltaChallenges.FencesApproach
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.TiersWidth.Results

/-! # Opening the last level and retaining the two square models -/

namespace GroupOptimization.GeneralDeltaIP.Fences

open WallGraph Terrace

theorem openPart : Open := by
  intro E V G f l o X Y levels T H
  refine ⟨⟨fun e he ↦ levels.route.live e he.1,fun e he ↦ levels.route.step e he.1⟩,
    ?_,?_,?_⟩
  · intro i hi il
    obtain ⟨live,tied⟩ := levels.rows i hi il
    refine ⟨live,Terrace.lift _ _ _ _ _ ?_ tied⟩
    rintro v ⟨_,eq⟩ ⟨hy,_⟩
    exact il.ne (eq.symm.trans (levels.endAt v hy))
  · rintro e ⟨he,low⟩
    by_cases ha : G.a e = o
    · exact Or.inr (Or.inl ha)
    by_cases hb : G.b e = o
    · exact Or.inr (Or.inr hb)
    have ord : e ∈ Torso.ordinary G o := ⟨he,ha,hb⟩
    refine Or.inl ⟨ord,?_,?_⟩
    · rintro ⟨hy,_⟩
      exact low ⟨he,(levels.endAt _ hy).ge,
        (levels.buffer _ hy _ ⟨e,ord,Or.inl ⟨rfl,rfl⟩⟩).ge⟩
    rintro ⟨hy,_⟩
    exact low ⟨he,(levels.buffer _ hy _ ⟨e,ord,Or.inr ⟨rfl,rfl⟩⟩).ge,
      (levels.endAt _ hy).ge⟩
  have keep (v : V) (out : v ∈ ({o} : Set V)ᶜ) (ok : v ∈ (Y \ T)ᶜ)
      (hit : v ∈ insert o Y) : v ∈ T := by
    by_contra miss
    exact ok ⟨hit.resolve_left (fun eq ↦ out eq),miss⟩
  rintro _ ⟨⟨e,he,rfl⟩|⟨e,he,rfl⟩,hit⟩
  · exact keep _ he.1.2.1 he.2.1 hit
  exact keep _ he.1.2.2 he.2.2 hit

theorem wide : Wide := by
  intro E V G f l k o X Y levels pos left right
  have inner : Tiers.Square G.a G.b (G.graph ∩ high G f l) Y k := by
    apply Tiers.transfer right Set.Subset.rfl
    rintro x hx y hy _ ⟨e,he,join⟩
    refine ⟨e,⟨he.1,he.1,?_⟩,join⟩
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(levels.endAt _ hx).ge,(levels.endAt _ hy).ge⟩
    exact ⟨(levels.endAt _ hy).ge,(levels.endAt _ hx).ge⟩
  have outer : Tiers.Square G.a G.b (G.graph ∩ (high G f l)ᶜ) X k := by
    apply Tiers.transfer left Set.Subset.rfl
    rintro x hx y _ _ ⟨e,he,join⟩
    refine ⟨e,⟨he.1,fun highEdge ↦ pos.not_ge ?_⟩,join⟩
    rw [← levels.start x hx]
    rcases join with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact highEdge.2.1
    exact highEdge.2.2
  obtain ⟨R,modelR,_⟩ := inner
  obtain ⟨L,modelL,_⟩ := outer
  exact ⟨⟨R,modelR⟩,L,modelL⟩

end GroupOptimization.GeneralDeltaIP.Fences
