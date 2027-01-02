-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.HP25.Alternate
public import GraphMinor.HP25.CrossTools
import GraphMinor.HP25.Lemma41Tools
import GraphMinor.HP25.Lemma43Reroute
import GraphMinor.HP25.Lemma43Tools

/-!
# Computable path and crossing search primitives for Section 5.3

This file provides purely computable, choice-free (`Option`-returning) graph-search primitives used
by the crossing extraction of Section 5.3 of Humeau and Pous:

1. `CrossingWalks G T` and `crossingWalksOfAlternate`: explicit pairs of walks witnessing a crossing
   of `T` in `G`, constructed computably from alternating `T`-paths without `Classical.choice`.
2. The walk search is a parameter: an instance of `WalkSearch V`, whose properties are
   `IsWalkSearch` (the walk found lies in `allowed ∪ {u, v}`, it is a path, and a walk is found
   whenever one exists), given by `LawfulWalkSearch V`. `findWalkIn` is one such search
   (`findWalkIn_isWalkSearch`). `findWalkFromTo` and `findWalkBetween` are built on the parameter,
   with soundness (`findWalkBetween_mem_and_support`) and completeness
   (`findWalkBetween_isSome_of_walk`).
3. `searchCrossWalk` and `runCandidateSearches`: computable single-candidate and multi-candidate
   crossing searches in `G - Z` between the two open arcs of `C` cut by the ends of `Z`, with
   soundness (`searchCrossWalk_valid`, `runCandidateSearches_valid`), search-count bounds
   (`searchCrossWalk_searches`, `runCandidateSearches_searches_le`), and completeness whenever a
   walk in `G - Z` connects the two arcs (`searchCrossWalk_isSome_of_walk_avoiding`,
   `searchCrossWalk_isSome_of_not_separates`, `searchCrossWalk_isSome_of_sup_edge_walk`).
4. `transferWalkOption`: computable transfer of a walk from `G'` to `G` when all its edges lie in
   `G`, returning `none` if and only if the walk uses an edge outside `G`.
-/

public section

namespace GraphMinor.HP25

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### 1. `CrossingWalks` and computable rotation of crossings -/

/-- A pair of walks `(Q, R)` in `G` with endpoints `(u₁, v₁)` and `(u₂, v₂)` representing a
crossing of `T`. -/
structure CrossingWalks (G : SimpleGraph V) (T : List V) where
  /-- First endpoint of `Q`. -/
  u₁ : V
  /-- Second endpoint of `Q`. -/
  v₁ : V
  /-- First endpoint of `R`. -/
  u₂ : V
  /-- Second endpoint of `R`. -/
  v₂ : V
  /-- First path of the crossing. -/
  Q : G.Walk u₁ v₁
  /-- Second path of the crossing. -/
  R : G.Walk u₂ v₂

/-! ### 2. Computable walk search (`findWalkIn` and `findWalkBetween`) -/

/-- **Computable walk search in an allowed vertex set (`findWalkIn`).**
Searches for a walk in `G` from `u` to `v` whose inner vertices belong to `allowed`. -/
@[expose] def findWalkIn [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → (u v : V) → Option (G.Walk u v)
  | [], u, v =>
    if h : u = v then
      some (h ▸ .nil)
    else if hadj : G.Adj u v then
      some (.cons hadj .nil)
    else
      none
  | w :: rest, u, v =>
    match findWalkIn G rest u v with
    | some p => some p
    | none =>
      match findWalkIn G rest u w, findWalkIn G rest w v with
      | some p₁, some p₂ => some ((p₁.append p₂).bypass)
      | _, _ => none

/-- Every vertex on a walk returned by `findWalkIn G allowed u v` is either `u`, `v`, or in
`allowed`. -/
theorem findWalkIn_support_subset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {allowed : List V} {u v : V} {p : G.Walk u v}
    (h : findWalkIn G allowed u v = some p) :
    ∀ x ∈ p.support, x = u ∨ x = v ∨ x ∈ allowed := by
  induction allowed generalizing u v p with
  | nil =>
    simp only [findWalkIn] at h
    split_ifs at h with huv hadj
    · subst huv
      injection h with hp
      subst hp
      intro x hx
      simp only [Walk.support_nil, List.mem_singleton] at hx
      exact Or.inl hx
    · injection h with hp
      subst hp
      intro x hx
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | cons w rest ih =>
    simp only [findWalkIn] at h
    split at h
    · rename_i p₀ hp₀
      injection h with hp
      subst hp
      intro x hx
      rcases ih hp₀ x hx with rfl | rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hx'))
    · split at h
      · rename_i p₁ p₂ hp₁ hp₂
        injection h with hp
        subst hp
        intro x hx
        have hx' := (p₁.append p₂).support_bypass_subset_support hx
        rw [Walk.mem_support_append_iff] at hx'
        rcases hx' with hx₁ | hx₂
        · rcases ih hp₁ x hx₁ with rfl | rfl | hx_in
          · exact Or.inl rfl
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hx_in))
        · rcases ih hp₂ x hx₂ with rfl | rfl | hx_in
          · exact Or.inr (Or.inr List.mem_cons_self)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hx_in))
      · simp at h

/-- **Completeness of `findWalkIn`:** if there exists a walk `q : G.Walk u v` whose inner vertices
lie in `allowed`, then `findWalkIn G allowed u v` returns `some` walk. -/
theorem findWalkIn_isSome_of_walk [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {allowed : List V} {u v : V} (q : G.Walk u v)
    (hq : ∀ x ∈ q.support, x ≠ u → x ≠ v → x ∈ allowed) :
    (findWalkIn G allowed u v).isSome = true := by
  induction allowed generalizing u v q with
  | nil =>
    set p := q.bypass
    have hp_sub : ∀ x ∈ p.support, x ∈ q.support := fun _ hx => q.support_bypass_subset_support hx
    simp only [findWalkIn]
    split_ifs with huv hadj
    · rfl
    · rfl
    · exfalso
      cases hp_eq : p with
      | nil => exact huv rfl
      | cons h₁ p' =>
        rename_i w
        cases hp'_eq : p' with
        | nil => exact hadj h₁
        | cons h₂ p'' =>
          have hwu : w ≠ u := (G.ne_of_adj h₁).symm
          have hwv : w ≠ v := by
            intro e
            subst e
            have hpath : p.IsPath := q.bypass_isPath
            rw [hp_eq, hp'_eq] at hpath
            have hnd := hpath.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.2.1 p''.end_mem_support
          have hw_mem : w ∈ p.support := by rw [hp_eq]; simp
          exact List.not_mem_nil (hq w (hp_sub w hw_mem) hwu hwv)
  | cons w rest ih =>
    set p := q.bypass
    have hp : p.IsPath := q.bypass_isPath
    have hp_sub : ∀ x ∈ p.support, x ∈ q.support := fun _ hx => q.support_bypass_subset_support hx
    simp only [findWalkIn]
    split
    · rfl
    · rename_i hnone
      by_cases hw_in : w ∈ p.support ∧ w ≠ u ∧ w ≠ v
      · obtain ⟨hw, hwu, hwv⟩ := hw_in
        have hp₁ : (findWalkIn G rest u w).isSome = true := by
          refine ih (p.takeUntil w hw) fun x hx hxu hxw => ?_
          have hxv : x ≠ v := fun e =>
            Walk.endpoint_notMem_support_takeUntil hp hw hwv.symm (e ▸ hx)
          have hx_mem := hq x (hp_sub x (p.support_takeUntil_subset_support hw hx)) hxu hxv
          exact (List.mem_cons.mp hx_mem).resolve_left hxw
        have hp₂ : (findWalkIn G rest w v).isSome = true := by
          refine ih (p.dropUntil w hw) fun x hx hxw hxv => ?_
          have hxu : x ≠ u := fun e =>
            start_notMem_support_dropUntil hp hw hwu (e ▸ hx)
          have hx_mem := hq x (hp_sub x (p.support_dropUntil_subset_support hw hx)) hxu hxv
          exact (List.mem_cons.mp hx_mem).resolve_left hxw
        obtain ⟨p₁, hp₁_eq⟩ := Option.isSome_iff_exists.mp hp₁
        obtain ⟨p₂, hp₂_eq⟩ := Option.isSome_iff_exists.mp hp₂
        simp [hp₁_eq, hp₂_eq]
      · have hrest : (findWalkIn G rest u v).isSome = true := by
          refine ih p fun x hx hxu hxv => ?_
          have hxw : x ≠ w := fun e => hw_in ⟨e ▸ hx, e ▸ hxu, e ▸ hxv⟩
          exact (List.mem_cons.mp (hq x (hp_sub x hx) hxu hxv)).resolve_left hxw
        rw [hnone] at hrest
        simp at hrest

/-- Every walk returned by `findWalkIn` is a path. -/
theorem findWalkIn_isPath [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {allowed : List V} {u v : V} {p : G.Walk u v}
    (h : findWalkIn G allowed u v = some p) : p.IsPath := by
  induction allowed generalizing u v p with
  | nil =>
    simp only [findWalkIn] at h
    split_ifs at h with huv hadj
    · subst huv
      injection h with hp
      subst hp
      exact Walk.IsPath.nil
    · injection h with hp
      subst hp
      exact Walk.IsPath.nil.cons (by simpa using G.ne_of_adj hadj)
  | cons w rest ih =>
    simp only [findWalkIn] at h
    split at h
    · rename_i p₀ hp₀
      injection h with hp
      subst hp
      exact ih hp₀
    · split at h
      · injection h with hp
        subst hp
        exact Walk.bypass_isPath _
      · simp at h

/-! ### The search as a parameter

The searches below are written for any walk search `find` of `G`, given as an instance of
`WalkSearch V`. The proofs use only the three properties of `IsWalkSearch`: the walk found has its
vertices in `allowed ∪ {u, v}`, it is a path, and a walk is found whenever one exists. The
search `findWalkIn` has these properties (`findWalkIn_isWalkSearch`). A breadth-first search has
them too, so the theorems also hold for the search that a program runs. -/

/-- The properties of a walk search `find` of `G` that the proofs use. Given a list `allowed` and
two vertices `u`, `v`, the search `find allowed u v` may return a walk of `G` from `u` to `v`. -/
structure IsWalkSearch (G : SimpleGraph V) (find : List V → (u v : V) → Option (G.Walk u v)) :
    Prop where
  /-- Every vertex of a walk found is `u`, `v`, or in `allowed`. -/
  support_subset : ∀ {allowed : List V} {u v : V} {p : G.Walk u v},
    find allowed u v = some p → ∀ x ∈ p.support, x = u ∨ x = v ∨ x ∈ allowed
  /-- Every walk found is a path. -/
  isPath : ∀ {allowed : List V} {u v : V} {p : G.Walk u v}, find allowed u v = some p → p.IsPath
  /-- A walk is found whenever some walk from `u` to `v` has all its inner vertices in
  `allowed`. -/
  isSome_of_walk : ∀ {allowed : List V} {u v : V} (q : G.Walk u v),
    (∀ x ∈ q.support, x ≠ u → x ≠ v → x ∈ allowed) → (find allowed u v).isSome = true

/-- A walk search, for every graph on `V` with decidable adjacency, passed to the searches of this
section as an instance. -/
class WalkSearch (V : Type*) where
  /-- `find G allowed u v` may return a walk of `G` from `u` to `v` with inner vertices in
  `allowed`. -/
  find : (G : SimpleGraph V) → [DecidableRel G.Adj] → List V → (u v : V) → Option (G.Walk u v)

/-- The walk search has the properties of `IsWalkSearch` on every graph. -/
class LawfulWalkSearch (V : Type*) [WalkSearch V] : Prop where
  /-- The properties of the search. -/
  isWalkSearch : ∀ (G : SimpleGraph V) [DecidableRel G.Adj], IsWalkSearch G (WalkSearch.find G)

/-- `findWalkIn` has the properties of `IsWalkSearch`. -/
theorem findWalkIn_isWalkSearch [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsWalkSearch G (findWalkIn G) :=
  ⟨findWalkIn_support_subset G, findWalkIn_isPath G, findWalkIn_isSome_of_walk G⟩

/-- The search `findWalkIn`, as a `WalkSearch`. -/
@[expose, instance_reducible] def findWalkInSearch [DecidableEq V] : WalkSearch V := ⟨fun G _ => findWalkIn G⟩

theorem findWalkInSearch_lawful [DecidableEq V] :
    @LawfulWalkSearch V findWalkInSearch :=
  @LawfulWalkSearch.mk V findWalkInSearch fun G _ => findWalkIn_isWalkSearch G

/-! ### 3. Cycle rotation / splitting helpers and `searchCrossWalk` -/

/-! ### 4. `runCandidateSearches` and `transferWalkOption` -/

/-! ### Part 5: Computable chain-to-walk conversion and candidate-chain search -/

/-! ### Part 6: Computable bridge extraction (`bridgeOfList`) -/

/-! ### Part 7: Computable candidate chains for Rules 1 to 4 (`undoEdgeCandidateChains`) -/

end GraphMinor.HP25
