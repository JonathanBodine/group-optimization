import GeneralDeltaIP.GridJoin.Parts

/-! # Joining disjoint skew circuits across a positive-capacity link -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

theorem joinCircuits : JoinCircuits := by
  intro E _ U C F c f dis zero con
  obtain ⟨H,link,cap⟩ := maximumLink U C F 1 dis con
  rw [link.formula,zero,nullity] at cap
  obtain ⟨J,jh,circ⟩ := Join.minimal
    (show rk (center U (C ∪ F)) H < H.ncard by omega)
  have links := link.subset jh
  obtain ⟨D,sub,dep,large⟩ := Join.large circ links.off.symm
  have ind := Join.independent c f dis zero links circ.nonempty sub dep
  have g := Join.lift circ links.off.symm sub ind dep
  have first := large C Set.subset_union_left c.dependency
  have second := large F Set.subset_union_right f.dependency
  have hit : (D ∩ C).Nonempty := by
    rcases (D ∩ C).eq_empty_or_nonempty with eq | ne
    · rw [eq,Set.ncard_empty] at first
      have := c.dep
      omega
    exact ne
  refine ⟨J ∪ D,g,hit.mono (Set.inter_subset_inter_left _ Set.subset_union_right),?_⟩
  have sep : Disjoint (D ∩ C) (D ∩ F) :=
    (dis.mono_left Set.inter_subset_right).mono_right Set.inter_subset_right
  have count := Set.ncard_union_eq sep
  rw [← Set.inter_union_distrib_left,Set.inter_eq_left.mpr sub] at count
  rw [Set.ncard_union_eq (links.off.symm.mono_right sub)]
  have := circ.dep
  omega

end GroupOptimization.GeneralDeltaIP.Grid
