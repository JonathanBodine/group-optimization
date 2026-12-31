import GeneralDeltaChallenges.TableDemands
import GeneralDeltaIP.TableExpose.Results
import GeneralDeltaIP.TableWitnesses.Results

/-! # Maximizing the minimum cost of two allowed demand lists -/

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Binary Relations Mark Module
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {P S T A B : Set E} {m : ℕ}

private theorem spans_more (full : Spans U P) (S : Set E) : Spans U (P ∪ S) :=
  le_antisymm (finrank_project_le U _) (full.ge.trans (Linking.mono U Set.subset_union_left))

private theorem cost_mono (U : Space E) (P D : Set E) (sa : S ⊆ A) (tb : T ⊆ B) :
    cost U P S T D ≤ cost U P A B D :=
  Nat.add_le_add (Linking.mono U (Set.union_subset_union_left _ sa))
    (Linking.mono U (Set.union_subset_union_left _ tb))

theorem best : Best := by
  intro E _ U P allow full empty closed
  choose order minimum using fun p : Set E × Set E ↦
    exactOrder U P p.1 p.2 (spans_more full _) (spans_more full _)
  let F := {p : Set E × Set E | allow p.1 p.2}
  obtain ⟨⟨A,B⟩,ok,top⟩ := Set.exists_max_image F order F.toFinite ⟨(∅,∅),empty⟩
  let m := order (A,B)
  obtain ⟨H,shows⟩ := expose U P A B m (spans_more full _) (spans_more full _) (minimum (A,B))
  obtain ⟨S,sa,T,tb,ms,mt,shrink⟩ := witnesses U P A B H m shows
  have lower := converse U P S T H m shrink
  refine ⟨S,T,m,closed A B ok S sa T tb,ms,mt,⟨lower,?_⟩,?_⟩
  · obtain ⟨D,sub,eq⟩ := (minimum (A,B)).2
    exact ⟨D,sub,le_antisymm ((cost_mono U P D sa tb).trans_eq eq) (lower D sub)⟩
  intro L R valid n bound
  obtain ⟨D,sub,eq⟩ := (minimum (L,R)).2
  exact (Nat.le_of_add_le_add_left ((bound D sub).trans_eq eq)).trans (top (L,R) valid)

theorem fullAssignment_of_demands (demands : AllDemands) : FullAssignment := by
  rintro E _ U P S T A B allow m _ ⟨_,_,_,⟨lower,_⟩,top⟩ valid
  apply demands U P S T A B m lower
  intro L la left R rb right
  by_contra miss
  apply Nat.not_succ_le_self m
  apply top (S ∪ L) (T ∪ R) (valid L la left R rb right)
  intro D sub
  have le := (lower D sub).trans (cost_mono U P D (Set.subset_union_left (t := L))
    (Set.subset_union_left (t := R)))
  have ne : cost U P (S ∪ L) (T ∪ R) D ≠ finrank (ZMod 2) U + m :=
    fun eq ↦ miss ⟨D,sub,eq⟩
  omega

end GroupOptimization.GeneralDeltaIP.TableCut
