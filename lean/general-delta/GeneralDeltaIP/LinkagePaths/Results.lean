import GeneralDeltaChallenges.LinkageBarrier
import GeneralDeltaIP.WallGraphSector.Results
import GroupOptimization.Digraph.Menger

/-! # Connected crossing sets or a small barrier -/

namespace GroupOptimization.GeneralDeltaIP.Linkage

open DirectedPaths WallGraph Traversal Finset
open scoped Classical

private theorem whole_chain {E V : Type} {a b : E → V} {l : List V}
    (chain : l.IsChain (Adj a b Set.univ)) : whole a b {v | v ∈ l} := by
  induction l with
  | nil =>
    intro w _ x hx
    exact False.elim (List.not_mem_nil hx)
  | cons u l ih =>
    cases l with
    | nil =>
      intro w _ x hx y hy
      simp at hx hy
      rw [hx, hy]
    | cons v l =>
      obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp chain
      have eq : {x | x ∈ u :: v :: l} = insert u {x | x ∈ v :: l} := by
        ext x
        simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
      rw [eq]
      exact Tied.adjoin (ih rest) (show v ∈ {x | x ∈ v :: l} from List.mem_cons_self) edge.flip

theorem alternatives : Alternatives := by
  intro E V _ a b A B m
  let G : Digraph V := ⟨Adj a b Set.univ⟩
  rcases linkage_or_barrier G A.toFinset B.toFinset m with
    ⟨L, start, stop⟩ | ⟨P, C, start, stop, _, step, small⟩
  · left
    let S (i : Fin m) := {v | v ∈ (L.paths i).verts}
    have inj : Function.Injective S := by
      intro i j eq
      have hi : (L.paths i).start ∈ S i := List.head_mem _
      have hj : (L.paths i).start ∈ S j := eq ▸ hi
      exact by_contra fun ne ↦ L.disjoint ne hi hj
    refine ⟨Set.range S, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      exact Set.disjoint_left.mpr fun _ hi hj ↦ L.disjoint (fun h ↦ ne (congrArg S h)) hi hj
    · rintro _ ⟨i, rfl⟩
      have first : (L.paths i).start ∈ A :=
        Set.mem_toFinset.mp (start (mem_image_of_mem _ (mem_univ i)))
      have last : (L.paths i).finish ∈ B :=
        Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ i)))
      exact ⟨whole_chain (L.paths i).chain, ⟨_, first, List.head_mem _⟩,
        ⟨_, last, List.getLast_mem _⟩⟩
    rw [Set.ncard_range_of_injective inj, Nat.card_fin]
  right
  have lift (x : V) (hx : x ∈ C) : x ∈ (P : Set V) ∪ (↑(C \ P) : Set V) := by
    by_cases hit : x ∈ P
    · exact .inl hit
    exact .inr (mem_sdiff.mpr ⟨hx, hit⟩)
  refine ⟨P, ↑(C \ P), ⟨fun x hx ↦ lift x (start (Set.mem_toFinset.mpr hx)), ?_, ?_,
    fun u hu v edge ↦ lift v (step u hu v edge)⟩, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hp hb ↦ disjoint_left.mp stop hp (Set.mem_toFinset.mpr hb)
  · exact Set.disjoint_left.mpr fun _ hp hk ↦ (mem_sdiff.mp hk).2 hp
  rwa [Set.ncard_coe_finset]

end GroupOptimization.GeneralDeltaIP.Linkage
