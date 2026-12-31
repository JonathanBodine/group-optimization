import GeneralDeltaChallenges.RelationLiteral
import GeneralDeltaIP.GroupNested.Results

/-! # Complementary literal types in one group

If both sides of a bipartition are literal types then every literal
belongs to one side. Applying this containment to a second bipartition
gives uniqueness up to exchanging its sides.
-/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Block

variable {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
    {T L : Rel E M} {s r : ℕ} {g : M → I} {C : Space I}
    {d e u v : E} {i : I} {F G : Set M}

theorem Literal.in_block (even : EvenMarks T) (mx : Maximum T s r)
    (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (hf : Literal L g d i F) (hc : Literal L g e i (fiber g i \ F))
    (hg : Literal L g u i G) : G ⊆ F ∨ G ⊆ fiber g i \ F := by
  rcases nested T L s r g C u d i G F even mx grp all hg hf with sub | sup | dis
  · exact .inl sub
  · rcases nested T L s r g C u e i G _ even mx grp all hg hc with sub | rest | dis
    · exact .inr sub
    · exfalso
      apply hg.1.2.2
      intro a ha
      by_cases h : a ∈ F
      · exact sup h
      exact rest ⟨ha,h⟩
    · refine .inl fun a ha ↦ ?_
      by_contra out
      exact Set.disjoint_left.mp dis ha ⟨hg.1.2.1 ha,out⟩
  exact .inr fun a ha ↦ ⟨hg.1.2.1 ha,Set.disjoint_left.mp dis ha⟩

theorem Literal.complementary (even : EvenMarks T) (mx : Maximum T s r)
    (grp : Grouped T L s r g C) (all : active L = Set.univ)
    (hf : Literal L g d i F) (hc : Literal L g e i (fiber g i \ F))
    (hg : Literal L g u i G) (hk : Literal L g v i (fiber g i \ G)) :
    G = F ∨ G = fiber g i \ F := by
  obtain ⟨a,ha⟩ := hg.1.1
  rcases Literal.in_block even mx grp all hf hc hg with left | right
  · rcases Literal.in_block even mx grp all hg hk hf with rev | dis
    · exact .inl (Set.Subset.antisymm left rev)
    exact ((dis (left ha)).2 ha).elim
  rcases Literal.in_block even mx grp all hg hk hc with rev | dis
  · exact .inr (Set.Subset.antisymm right rev)
  exact ((dis (right ha)).2 ha).elim

end GroupOptimization.GeneralDeltaIP.Relations
