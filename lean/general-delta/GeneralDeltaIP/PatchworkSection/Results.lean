import GeneralDeltaChallenges.PatchworkSplit
import GeneralDeltaIP.PatchworkTable.Results

/-! # Restricting a supported display word to one neighborhood -/

namespace GroupOptimization.GeneralDeltaIP.Patchwork

open Binary Relations TableRegion Subdivision PotentialTable

variable {E I F V H : Type} {a z : E → V} {T : Relations.Rel F V}
    {q : F → H} {o : V} {N : I → Set V} {M : I → Set H} {L : I → Set E}

/-- A summand that contributes to the retained neighborhood may use the
original solution. The remaining summands may use zero. -/
private theorem mask_solution [Fintype F] [Fintype V] [Fintype H]
    (faith : Faithful T) (parts : Supports T q) (home : Home T q o N M)
    (i : I) (w : Bits F) (u : Bits V) (sol : Sum.elim w u ∈ dual T)
    (zero : u o = 0) (away : ∀ v, v ∉ ⋃ j, N j → u v = 0)
    (off : ∀ e, (∀ j, q e ∉ M j) → w e = 0) :
    Sum.elim ((q ⁻¹' M i).indicator w) ((N i).indicator u) ∈ dual T := by
  apply paste T q faith parts
  intro h
  by_cases keep : h ∈ M i ∨ ∃ v ∈ N i, v ≠ o ∧ meets T q h v
  · refine ⟨_,sol,?_,?_⟩
    · rintro e rfl
      change w e = _
      by_cases hit : q e ∈ M i
      · exact (Set.indicator_of_mem (show e ∈ q ⁻¹' M i from hit) w).symm
      rw [Set.indicator_of_notMem (show e ∉ q ⁻¹' M i from hit)]
      refine off e fun j hj ↦ ?_
      obtain ⟨v,hv,ne,contact⟩ := keep.resolve_left hit
      have eq := home.2 i j _ v v hv (home.1 j _ hj v ne contact) ne ne contact contact
      exact hit (eq.symm ▸ hj)
    intro v contact
    change u v = _
    by_cases hit : v ∈ N i
    · exact (Set.indicator_of_mem hit u).symm
    rw [Set.indicator_of_notMem hit]
    by_cases ne : v = o
    · exact ne.symm ▸ zero
    apply away
    intro mem
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
    rcases keep with hh | ⟨s,hs,diff,touch⟩
    · exact hit (home.1 i h hh v ne contact)
    exact hit ((home.2 i j h s v hs hj diff ne touch contact).symm ▸ hj)
  refine ⟨0,(dual T).zero_mem,?_,?_⟩
  · rintro e rfl
    exact (Set.indicator_of_notMem
      (show e ∉ q ⁻¹' M i from fun h ↦ keep (.inl h)) w).symm
  intro v contact
  by_cases hit : v ∈ N i
  · have eq : v = o := by_contra fun ne ↦ keep (.inr ⟨v,hit,ne,contact⟩)
    exact ((Set.indicator_of_mem hit u).trans (eq.symm ▸ zero)).symm
  exact (Set.indicator_of_notMem hit u).symm

/-- On an edge touching the retained neighborhood both endpoint potentials
are unchanged. Edges outside the listed sets have zero original difference. -/
private theorem mask_diff (edges : Edges a z N L) (i : I) (u : Bits V)
    (away : ∀ v, v ∉ ⋃ j, N j → u v = 0)
    (off : ∀ e, e ∉ ⋃ j, L j → diff (ZMod 2) a z u e = 0) :
    diff (ZMod 2) a z ((N i).indicator u) = (L i).indicator (diff (ZMod 2) a z u) := by
  funext e
  by_cases touch : a e ∈ N i ∨ z e ∈ N i
  · have fix (v : V) (unique : ∀ j, v ∈ N j → i = j) : (N i).indicator u v = u v := by
      by_cases hv : v ∈ N i
      · exact Set.indicator_of_mem hv _
      rw [Set.indicator_of_notMem hv]
      exact (away v (fun h ↦ by
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
        exact hv ((unique j hj).symm ▸ hj))).symm
    have left : (N i).indicator u (a e) = u (a e) := by
      rcases touch with h|h
      · exact Set.indicator_of_mem h _
      exact fix _ fun j hj ↦ (edges.2 j i e hj h).symm
    have right : (N i).indicator u (z e) = u (z e) := by
      rcases touch with h|h
      · exact fix _ fun j hj ↦ edges.2 i j e h hj
      exact Set.indicator_of_mem h _
    change (N i).indicator u (z e) - (N i).indicator u (a e) = _
    rw [left,right]
    by_cases hit : e ∈ L i
    · rw [Set.indicator_of_mem hit]; rfl
    rw [Set.indicator_of_notMem hit]
    apply off
    intro mem
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp mem
    obtain ⟨l,r⟩ := edges.1 j e hj
    have eq : i = j := touch.elim (fun h ↦ edges.2 i j e h r) (fun h ↦ (edges.2 j i e l h).symm)
    exact hit (eq.symm ▸ hj)
  push Not at touch
  have out : e ∉ L i := fun he ↦ touch.1 (edges.1 i e he).1
  change (N i).indicator u (z e) - (N i).indicator u (a e) = _
  rw [Set.indicator_of_notMem touch.2,Set.indicator_of_notMem touch.1,
    Set.indicator_of_notMem out,sub_self]

theorem splitSections : SplitSections := by
  intro E I F V H _ _ _ a z T q o N M L faith even parts _ _ home edges exterior i x hx off
  obtain ⟨u,zero,sol,eq⟩ := ground T a z o even x hx
  have outside (e : E) (h : e ∉ ⋃ j, L j) : diff (ZMod 2) a z u e = 0 := by
    rw [eq]
    refine off (.inr e) ?_
    simpa [labels] using h
  have vanish (e : F) (h : ∀ j, q e ∉ M j) : phys F E x e = 0 := by
    refine off (.inl e) ?_
    simpa [labels] using h
  have away := exterior u zero outside
  have masked := mask_solution faith parts home i _ u sol zero away vanish
  refine ⟨_,masked,?_⟩
  have diffEq := (mask_diff edges i u away outside).trans (congrArg (L i).indicator eq)
  funext e
  rcases e with e|e
  · change (q ⁻¹' M i).indicator (phys F E x) e = _
    by_cases h : q e ∈ M i <;> simp [labels,Set.indicator,h]
    rfl
  change diff (ZMod 2) a z ((N i).indicator u) e = _
  rw [diffEq]
  by_cases h : e ∈ L i <;> simp [labels,Set.indicator,h]
  rfl

end GroupOptimization.GeneralDeltaIP.Patchwork
