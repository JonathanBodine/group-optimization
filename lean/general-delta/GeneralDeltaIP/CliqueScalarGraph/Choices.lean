import GeneralDeltaIP.CliqueScalarGraph.Basic

/-! # The scalar contact graph from local trace choices -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Matrix Relations Block ScalarChoices
open scoped Classical

theorem scalarGraph_of_choices (pairs : ContactPairs) (scalar : ScalarDichotomy) :
    ScalarGraph := by
  intro E M _ _ A S comp f g X even small
  obtain ⟨rank,read,realize⟩ := pairs A S comp f even small
  rcases scalar A S comp f g rank with ⟨σ,potential⟩ | unique
  · refine ⟨σ,∅,Set.empty_subset _,?_,fun _ _ ↦ potential⟩
    intro i hi j hj ne b
    constructor
    · rintro ⟨x,hx,e,rfl⟩
      exact .inl (by rw [potential x hx.1,e,pair_dot])
    rintro (rfl|l|r)
    · obtain ⟨x,hx,e⟩ := realize i hi j hj ne
      exact ⟨x,hx,e,by rw [potential x hx.1,e,pair_dot]⟩
    · exact l.elim
    exact r.elim
  by_cases all : ∀ i ∈ contacts X f, ∀ j ∈ contacts X f, i ≠ j →
      ∀ b, Carries X f g i j b
  · exact ⟨0,contacts X f,Set.Subset.rfl,fun i hi j hj ne b ↦
      iff_of_true (all i hi j hj ne b) (.inr (.inl hi)),fun ne eq ↦ (ne.ne_empty eq).elim⟩
  push Not at all
  obtain ⟨p,hp,q,hq,ne,b,miss⟩ := all
  have mem (i) (hi : i ∈ contacts X f) (j) (hj : j ∈ contacts X f) (diff : i ≠ j) :
      pair i j ∈ X.map f := by
    obtain ⟨x,hx,e⟩ := realize i hi j hj diff
    exact ⟨x,hx.1,e⟩
  have only := unique _ (mem p hp q hq ne) (nonzero ne) b miss
  have other (i) (hi : i ∈ contacts X f) (j) (hj : j ∈ contacts X f)
      (diff : i ≠ j) (different : pair i j ≠ pair p q) (c : ZMod 2) : Carries X f g i j c := by
    by_contra fail
    exact different (only _ (mem i hi j hj diff) (nonzero diff) c fail).1.symm
  obtain ⟨σ,graph⟩ := exceptional ne miss (realize p hp q hq ne) other
  refine ⟨σ,contacts X f \ {p,q},Set.sdiff_subset,graph,?_⟩
  intro _ empty
  obtain ⟨_,⟨x,hx,rfl⟩,nz,different⟩ := (only _ (mem p hp q hq ne) (nonzero ne) b miss).2.2
  obtain ⟨i,hi,j,hj,diff,eq⟩ := read x hx nz
  rw [eq] at different
  rcases outside diff different with left | right
  · exact (empty.subset (show i ∈ contacts X f \ {p,q} from ⟨hi,left⟩)).elim
  exact (empty.subset (show j ∈ contacts X f \ {p,q} from ⟨hj,right⟩)).elim

end GroupOptimization.GeneralDeltaIP.Clique
