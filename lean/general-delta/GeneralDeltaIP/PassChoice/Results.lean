import GeneralDeltaChallenges.PassParts

/-! # A uniform proof for either of two families -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

private theorem flexEither {P Q : Gain.Family} {a d : ℕ}
    (hp : Flexible P a d) (hq : Flexible Q a d) :
    Flexible (either P Q) a d := by
  intro ε pos
  obtain ⟨δ,dp,left⟩ := hp ε pos
  obtain ⟨σ,sp,right⟩ := hq ε pos
  refine ⟨min δ σ,lt_min dp sp,?_⟩
  rintro N n h k r T W U e rank frame comp (p|q) b x ⟨load,ker,gain⟩
  · exact left T W U e rank frame comp p b x
      ⟨fun i ↦ ⟨(load i).1,(load i).2.trans (min_le_left _ _)⟩,ker,gain⟩
  exact right T W U e rank frame comp q b x
    ⟨fun i ↦ ⟨(load i).1,(load i).2.trans (min_le_right _ _)⟩,ker,gain⟩

theorem admitsEither : Either := by
  intro P Q p q
  constructor
  · rintro N h n T (hp|hq) s hs π onto
    · exact Or.inl (p.copies _ hp s hs π onto)
    exact Or.inr (q.copies _ hq s hs π onto)
  · rintro N h T (hp|hq) S
    · exact Or.inl (p.restrict _ hp S)
    exact Or.inr (q.restrict _ hq S)
  intro c
  obtain ⟨A,sa,⟨k,pa⟩,fa⟩ := p.transfer c
  obtain ⟨B,sb,⟨l,pb⟩,fb⟩ := q.transfer c
  refine ⟨either A B,?_,⟨max k l,?_⟩,fun a d hd ↦ flexEither (fa a d hd) (fb a d hd)⟩
  · rintro N h T (ha|hb) s hs
    · exact Or.inl (sa _ ha s hs)
    exact Or.inr (sb _ hb s hs)
  rintro N h T (hp|hq) one lim
  · obtain ⟨Z,bound,ok⟩ := pa T hp one lim
    exact ⟨Z,bound.trans (le_max_left _ _),Or.inl ok⟩
  obtain ⟨Z,bound,ok⟩ := pb T hq one lim
  exact ⟨Z,bound.trans (le_max_right _ _),Or.inr ok⟩

end GroupOptimization.GeneralDeltaIP.Terrain
