import GeneralDeltaIP.GroupActive.Groups

/-! # Extending a repair by zero at the unused marks -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Module Block Wing
open scoped Classical

namespace Prune

variable {E M : Type} {D : Set M}

theorem generate {U : Space D} (gen : Generated U) : Generated (U.map (pad D)) := by
  apply (Submodule.map_mono (f := pad D) gen).trans
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨z,⟨hz,wtz⟩,rfl⟩
  exact ⟨⟨z,hz,rfl⟩,(pad_weight z).le.trans wtz⟩

theorem pairGen {W : Rel E D} (gen : PairGen W) : PairGen (W.map (expand E D)) := by
  intro S
  have eq : attainable (W.map (expand E D)) S = (attainable W S).map (pad D) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨⟨y,hy,rfl⟩,pin⟩ := mem_center_iff.mp hx
      refine ⟨_,⟨y,mem_center_iff.mpr ⟨hy,?_⟩,rfl⟩,rfl⟩
      rintro _ ⟨e,he,rfl⟩
      exact pin _ ⟨e,he,rfl⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨h,pin⟩ := mem_center_iff.mp hx
    refine ⟨_,mem_center_iff.mpr ⟨⟨x,h,rfl⟩,?_⟩,rfl⟩
    rintro _ ⟨e,he,rfl⟩
    exact pin _ ⟨e,he,rfl⟩
  rw [eq]
  exact generate (gen S)

theorem restore [Fintype E] [Fintype M] {T : Rel E M} {k : ℕ}
    (sub : active T ⊆ D) (repair : Repaired (prune T D) k) : Repaired T k := by
  obtain ⟨W,le,dim,gen⟩ := repair
  refine ⟨W.map (expand E D),?_,?_,pairGen gen⟩
  · exact fun x hx ↦ ⟨_,le ⟨x,hx,rfl⟩,invert sub hx⟩
  rw [rank sub] at dim
  exact (Submodule.finrank_map_le _ _).trans dim

end Prune

theorem dropInactive : DropInactive := by
  intro full E M I _ _ _ T L s r g C even faithful mx pos grp eq
  have sub : active T ⊆ active T := Set.Subset.refl _
  apply Prune.restore sub
  exact full _ _ s r _ C (Prune.even sub even) (Prune.faithful _ faithful)
    (Prune.maximum sub mx) pos (Prune.grouped sub eq grp) (Prune.full eq)

end GroupOptimization.GeneralDeltaIP.Relations
