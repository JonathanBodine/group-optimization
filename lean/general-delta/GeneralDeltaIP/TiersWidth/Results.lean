import GeneralDeltaChallenges.TiersLayers
import GeneralDeltaIP.InteriorStars.Basic

/-! # Transferring grid models on the two sides of a separator -/

namespace GroupOptimization.GeneralDeltaIP.Tiers

open WallGraph

theorem transfer : Transfer := by
  rintro E I V k a b H l r L A B ⟨T,model,inside⟩ sub keep
  refine ⟨T,⟨model.live,model.apart,?_,?_⟩,fun i ↦ (inside i).trans sub⟩
  · intro i w flat
    apply model.tied i w
    intro x hx y hy adj
    by_cases eq : x = y
    · exact congrArg w eq
    exact flat x hx y hy (keep x (inside i hx) y (inside i hy) eq adj)
  intro e
  obtain ⟨x,hx,y,hy,adj⟩ := model.crosses e
  have ne : x ≠ y := fun eq ↦ Interior.ends_ne e (model.apart _ _ x hx (eq.symm ▸ hy))
  exact ⟨x,hx,y,hy,keep x (inside _ hx) y (inside _ hy) ne adj⟩

theorem width : Width := by
  intro E V k G H S A B sub split left right
  have inner : Square G.a G.b (G.graph ∩ S) A k := by
    apply transfer left Set.Subset.rfl
    rintro x hx y _ _ ⟨e,he,join⟩
    refine ⟨e,⟨sub he,split.2.1 ⟨he,?_⟩⟩,join⟩
    rcases join with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl (h.symm ▸ hx)
    exact Or.inr (h.symm ▸ hx)
  have outer : Square G.a G.b (G.graph ∩ Sᶜ) (A ∪ B)ᶜ k := by
    apply transfer right Set.Subset.rfl
    rintro x hx y _ _ ⟨e,he,join⟩
    refine ⟨e,⟨sub he,fun hs ↦ hx ?_⟩,join⟩
    obtain ⟨_,ha,hb⟩ := split.2.2 hs
    rcases join with ⟨h,_⟩ | ⟨_,h⟩
    · exact h ▸ ha
    exact h ▸ hb
  obtain ⟨L,modelL,_⟩ := inner
  obtain ⟨R,modelR,_⟩ := outer
  exact ⟨⟨L,modelL⟩,R,modelR⟩

end GroupOptimization.GeneralDeltaIP.Tiers
