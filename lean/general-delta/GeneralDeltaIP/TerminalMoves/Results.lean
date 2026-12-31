import GeneralDeltaChallenges.TerminalMoves
import GeneralDeltaIP.TerminalNeighbors.Results
import GeneralDeltaIP.TerminalParity.Results
import GeneralDeltaIP.TerminalStar.Results

/-! # Sending three marked bits to roots

The closed neighborhood of a free set includes the set and its gate.
Removing three marks leaves strict slack. Each nontrivial bond inside an
assignment fiber is realized by a column that vanishes under the assignment.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Relations Function
open scoped Classical

theorem makeBoard : MakeBoard := by
  intro K _ _ _ M V _ _ S Q t h _ bound z J marks size bits
  refine ⟨Set.disjoint_sdiff_left,marks,bits,?_,?_,?_⟩
  · rintro u hu v ⟨hit,off⟩
    refine ⟨?_,off⟩
    rcases hit with rfl|⟨⟨x,hx,hv⟩,_⟩
    · exact .inl hu
    by_cases root : v ∈ roots M V
    · exact .inr root
    exact .inl ⟨⟨x,hx.1,hv⟩,root⟩
  · exact fun u _ off ↦ ⟨.inl rfl,off⟩
  intro U sub ne
  have cover : U ∪ gate S h U ⊆ hood (moves S h J) U ∪ J := by
    intro v hv
    by_cases mark : v ∈ J
    · exact .inr mark
    left
    rcases hv with hv|⟨⟨x,⟨hx,u,hu,hit⟩,mem⟩,out⟩
    · exact ⟨v,hv,.inl rfl,mark⟩
    have diff : v ≠ u := by rintro rfl; exact out hu
    exact ⟨u,hu,.inr ⟨⟨x,⟨hx,u,rfl,hit⟩,mem⟩,diff⟩,mark⟩
  have high := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
  have dis : Disjoint U (gate S h U) := Set.disjoint_sdiff_right
  rw [Set.ncard_union_eq dis] at high
  have low := bound U sub ne
  omega

theorem toRoots : ToRoots := by
  intro K _ _ _ M V _ _ S Q t h d z J g p
  have incl : Bonds (free S h) (moves S h J) g ≤ (lin (internal S h g)).map h := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,_,v,⟨hit,_⟩,same,rfl⟩
    rcases hit with rfl|⟨⟨x,⟨hx,w,wu,hw⟩,hv⟩,ne⟩
    · rw [self_pair]
      exact Submodule.zero_mem _
    change w = u at wu
    subst w
    obtain ⟨a,eq⟩ := Star.end_at (d.edges x hx) hv
    rw [eq] at hw
    have ua : u = a := (mem_pair.mp hw).elim And.left (fun e ↦ (ne e.1.symm).elim)
    subst a
    exact ⟨x,Submodule.subset_span ⟨hx,by rw [eq,collapse_pair,same,self_pair]⟩,eq⟩
  exact ⟨p.fixes,p.sends,fun u hu ↦ incl (p.paths u hu)⟩

theorem parityMove : ParityMove := by
  intro K _ _ _ M V _ _ S Q t h d strong x hx large
  obtain ⟨J,marks,size⟩ := Set.exists_subset_card_eq (show 3 ≤ (support (h x)).ncard from large)
  have bits : support (h x) ⊆ free S h ∪ roots M V := by
    intro v hv
    by_cases root : v ∈ roots M V
    · exact .inr root
    exact .inl ⟨(support_whole d hx hv).resolve_right root,root⟩
  have board := makeBoard S Q t h d (neighbors S Q t h d strong) (h x) J marks size bits
  obtain ⟨g,p⟩ := parityCells _ _ _ _ _ board
  exact ⟨g,toRoots S Q t h d (h x) J g p,size.symm.trans_le p.odd⟩

end GroupOptimization.GeneralDeltaIP.Terminal
