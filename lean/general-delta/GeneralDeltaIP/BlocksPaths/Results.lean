import GeneralDeltaChallenges.OddPathPacking
import GeneralDeltaIP.RobustMarks.Remove

/-! # Blocking regular paths by the unrepresented exposed sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset DirectedPaths Relation
open scoped Classical

variable {V : Type} [Fintype V] {D : Digraph (State V)} {R Y : Finset (State V)}

private theorem retained {a : State V} (safe : a.1 ∉ obstructed R Y)
    (absent : mate a ∉ R) : a ∈ R ∧ a ∈ Y := by
  have site : a.1 ∈ sites R := by
    by_contra h
    exact safe (mem_union.mpr (.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩)))
  obtain ⟨b,hb,eq⟩ := mem_image.mp site
  have ha : a ∈ R := by
    rcases mate_cases eq with rfl|rfl
    · exact hb
    · exact (absent hb).elim
  refine ⟨ha,?_⟩
  by_contra out
  exact safe (mem_union.mpr (.inr (mem_image.mpr
    ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,absent⟩,out⟩,rfl⟩)))

/-- The current exposed starting site is absent from the remaining suffix.
At a new exposed state the invariant restarts there. -/
private theorem last_retained (choice : Chosen D R Y) (L : List (State V))
    (a x : State V) (ha : a ∈ R) (hx : x ∈ Y)
    (reach : ReflTransGen (fun u v ↦ Edge D u v ∧ v ∈ R) x a)
    (old : x.1 ∉ L.map Prod.fst) (chain : (a :: L).IsChain D.Adj)
    (nd : (L.map Prod.fst).Nodup)
    (avoid : ∀ i ∈ L.map Prod.fst, i ∉ obstructed R Y) :
    (a :: L).getLast (by simp) ∈ R := by
  induction L generalizing a x with
  | nil => exact ha
  | cons b L ih =>
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have safe := avoid b.1 (List.mem_cons_self ..)
    have rest : ∀ i ∈ L.map Prod.fst, i ∉ obstructed R Y :=
      fun i hi ↦ avoid i (List.mem_cons_of_mem _ hi)
    by_cases hm : mate b ∈ R
    · have step : Edge D a (mate b) := .inr (by rwa [mate_twice])
      have lifted := reach.tail ⟨step,hm⟩
      have hb : b ∈ R := by
        by_contra out
        have hy := (retained (a := mate b) safe (by rwa [mate_twice])).2
        have eq := choice.2 x hx (mate b) hy lifted
        apply old
        rw [eq]
        exact List.mem_cons_self ..
      have back : Edge D (mate b) b := .inl (mate_twice b).symm
      exact ih b x hb hx (lifted.tail ⟨back,hb⟩)
        (fun h ↦ old (List.mem_cons_of_mem _ h)) tail nodup rest
    · obtain ⟨hb,hy⟩ := retained safe hm
      exact ih b b hb hy .refl fresh tail nodup rest

theorem blocksPaths : BlocksPaths := by
  intro V _ D S R Y _ sub choice L path dis
  obtain ⟨chain,nd,ne,start,finish⟩ := path
  cases L with
  | nil => exact ne rfl
  | cons a L =>
    have avoid : ∀ i ∈ (a :: L).map Prod.fst, i ∉ obstructed R Y :=
      fun _ hi ↦ disjoint_left.mp dis (List.mem_toFinset.mpr hi)
    have absent : mate a ∉ R :=
      fun h ↦ (mem_sdiff.mp (sub h)).2 (mem_image_of_mem mate start)
    obtain ⟨ha,hy⟩ := retained (avoid a.1 (List.mem_cons_self ..)) absent
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have last := last_retained choice L a a ha hy .refl fresh chain nodup
      (fun i hi ↦ avoid i (List.mem_cons_of_mem _ hi))
    exact (mem_sdiff.mp (sub last)).2 (mem_image.mpr ⟨_,finish,mate_twice _⟩)

end GroupOptimization.GeneralDeltaIP.Flow
