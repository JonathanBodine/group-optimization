import GeneralDeltaChallenges.RobustMarks
import GeneralDeltaIP.CriticalLift.Sites

/-! # A physically simple path supporting a negative walk

Start with a simple state path to the opposite state. Remove initial
vertices while the projection still repeats a site. The last removed
state has its mate in the remaining trail, so the trail retains all
the physical sites of a negative walk.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset BrambleWall DirectedPaths
open scoped Classical

variable {V I : Type} {f : I → Dart V} {R : Finset V} {x : State V} {L : List (State V)}

private theorem negative_suffix (chain : (x :: L).IsChain (directed f).Adj) (hm : mate x ∈ L) :
    Negative f (used L) := by
  let G := lift (Set.range f)
  let A := both (used L)
  have mem (v : State V) (h : v ∈ L) : v ∈ A :=
    in_both.mpr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h, rfl⟩))
  have hx : x ∈ A := in_both.mpr ((in_both (x := mate x)).mp (mem _ hm))
  have ch : (x :: L).IsChain (fun u v ↦ G.adj u v ∧ v ∈ A) := by
    apply chain.imp_of_mem_imp
    intro u v _ hv edge
    refine ⟨lift_edge edge, ?_⟩
    rcases List.mem_cons.mp hv with rfl | h
    · exact hx
    exact mem _ h
  have reach : ∀ v ∈ x :: L, ∃ k, G.Walk A k x v := by
    apply ch.induction (fun v ↦ ∃ k, G.Walk A k x v) (x :: L)
    · rintro u v ⟨e, hv⟩ ⟨k, path⟩
      exact ⟨k+1, path.trans (.step path.right e (.here hv))⟩
    exact fun _ ↦ ⟨0, .here hx⟩
  obtain ⟨k, path⟩ := reach _ (List.mem_cons_of_mem _ hm)
  exact ⟨k, x, mate_distinct _, k, le_rfl, path⟩

private theorem opposite {x y : State V} (same : y.1 = x.1) (ne : y ≠ x) : y = mate x := by
  obtain ⟨u, b⟩ := x
  obtain ⟨v, c⟩ := y
  change v = u at same
  subst v
  cases b <;> cases c <;> simp_all [mate]

private theorem trim (chain : L.IsChain (directed f).Adj) (nd : L.Nodup)
    (inside : ∀ v ∈ L, v.1 ∈ R) (dup : ¬ (L.map Prod.fst).Nodup) :
    ∃ T, Trail f R T ∧ Negative f (used T) := by
  induction L with
  | nil => simp at dup
  | cons x L ih =>
    have rest : ∀ v ∈ L, v.1 ∈ R := fun v h ↦ inside v (List.mem_cons_of_mem _ h)
    by_cases clean : (L.map Prod.fst).Nodup
    · have mem : x.1 ∈ L.map Prod.fst := by
        by_contra fresh
        exact dup (List.nodup_cons.mpr ⟨fresh, clean⟩)
      obtain ⟨y, hy, same⟩ := List.mem_map.mp mem
      have ne : y ≠ x := fun e ↦ (List.nodup_cons.mp nd).1 (e ▸ hy)
      exact ⟨L, ⟨chain.tail, clean, rest⟩, negative_suffix chain (opposite same ne ▸ hy)⟩
    exact ih chain.tail nd.tail rest clean

theorem negativeTrail : NegativeTrail := by
  intro V I _ f S strong stable
  obtain ⟨x, hx⟩ := strong.1
  obtain ⟨p, start, finish, inside⟩ := strong.2 x hx (mate x) (stable x hx)
  apply trim p.chain p.nodup (fun v h ↦ mem_image_of_mem _ (inside v h))
  intro nd
  have first : x ∈ p.verts := start ▸ List.head_mem p.nonempty
  have last : mate x ∈ p.verts := finish ▸ List.getLast_mem p.nonempty
  exact mate_distinct x (List.inj_on_of_nodup_map nd last first rfl)

end GroupOptimization.GeneralDeltaIP.Flow
