import GeneralDeltaChallenges.DirectedPacking
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
# Strong subsets of live directed sets

To extend a simple path by an arc, stop at the earlier occurrence of
the new endpoint if there is one. Reachability is then closed under
arcs, and a smallest live subset must be strongly connected.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open BrambleWall DirectedPaths Finset

variable {V : Type} {D : Digraph V} {A B : Finset V} {x y z : V}

private def Joins (D : Digraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ p : DirPath D, p.start = x ∧ p.finish = y ∧ ∀ w ∈ p.verts, w ∈ A

private theorem Joins.refl (D : Digraph V) (hx : x ∈ A) : Joins D A x x := by
  let p : DirPath D := ⟨⟨[x], by simp, by simp⟩, by simp⟩
  exact ⟨p, rfl, rfl, by simpa [p]⟩

private theorem Joins.step (h : Joins D A x y) (e : D.Adj y z) (hz : z ∈ A) :
    Joins D A x z := by
  obtain ⟨p, rfl, rfl, inside⟩ := h
  by_cases seen : z ∈ p.verts
  · obtain ⟨s, t, repr⟩ := List.append_of_mem seen
    have pre : s ++ [z] <+: p.verts := ⟨t, by simp [repr]⟩
    let q : DirPath D :=
      ⟨⟨s ++ [z], by simp, p.chain.prefix pre⟩, pre.nodup p.nodup⟩
    refine ⟨q, ?_, List.getLast_append_singleton s, fun w hw ↦ inside w (pre.subset hw)⟩
    change (s ++ [z]).head _ = p.verts.head _
    have eq : p.verts = (s ++ [z]) ++ t := by simp [repr]
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, eq]
    simp [List.head?_append]
  · have ch : (p.verts ++ [z]).IsChain D.Adj := by
      apply p.chain.append (by simp)
      simpa [List.getLast?_eq_some_getLast p.nonempty, DirPath.finish, DirWalk.finish] using e
    have nd : (p.verts ++ [z]).Nodup := by
      exact List.nodup_append'.mpr ⟨p.nodup, by simp, by simpa using seen⟩
    let q : DirPath D := ⟨⟨_, by simp, ch⟩, nd⟩
    refine ⟨q, List.head_append_of_ne_nil p.nonempty, List.getLast_append_singleton _, ?_⟩
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact inside w hw
    · rwa [List.mem_singleton.mp hw]

private theorem Joins.trans (h : Joins D A x y) (k : Joins D A y z) : Joins D A x z := by
  obtain ⟨p, rfl, rfl, inside⟩ := k
  have ch : p.verts.IsChain (fun u v ↦ D.Adj u v ∧ v ∈ A) :=
    p.chain.imp_of_mem_imp fun _ v _ hv e ↦ ⟨e, inside v hv⟩
  exact ch.induction (Joins D A x) p.verts (fun _ _ e prev ↦ prev.step e.1 e.2)
    (fun _ ↦ h) p.finish (List.getLast_mem _)

private theorem Joins.mono (h : Joins D A x y) (le : A ⊆ B) : Joins D B x y := by
  obtain ⟨p, start, finish, inside⟩ := h
  exact ⟨p, start, finish, fun w hw ↦ le (inside w hw)⟩

theorem strong_core {V : Type} [Fintype V] [DecidableEq V]
    {D : Digraph V} {A : Finset V} (h : Live D A) :
    ∃ S ⊆ A, Live D S ∧ SimpleIsStronglyConnectedSet D S := by
  classical
  let choices := A.powerset.filter (Live D)
  obtain ⟨S, hS, best⟩ := choices.exists_min_image Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, h⟩⟩
  obtain ⟨sub, live⟩ := mem_filter.mp hS
  have le := mem_powerset.mp sub
  refine ⟨S, le, live, live.1, ?_⟩
  intro u hu v hv
  let R := S.filter (Joins D S u)
  have rs : R ⊆ S := filter_subset ..
  have hr : Live D R := by
    refine ⟨⟨u, mem_filter.mpr ⟨hu, Joins.refl D hu⟩⟩, ?_⟩
    intro w hw
    obtain ⟨p, path⟩ := mem_filter.mp hw
    obtain ⟨j, hj, e⟩ := live.2 w p
    exact ⟨j, mem_filter.mpr ⟨hj, path.step e hj⟩, e⟩
  have eq := eq_of_subset_of_card_le rs (best R (mem_filter.mpr
    ⟨mem_powerset.mpr (rs.trans le), hr⟩))
  have vr : v ∈ R := eq.symm ▸ hv
  exact (mem_filter.mp vr).2

theorem strong_union {V : Type} [Fintype V] [DecidableEq V]
    {D : Digraph V} {A B : Finset V}
    (ha : SimpleIsStronglyConnectedSet D A) (hb : SimpleIsStronglyConnectedSet D B)
    (hi : (A ∩ B).Nonempty) : SimpleIsStronglyConnectedSet D (A ∪ B) := by
  obtain ⟨w, hw⟩ := hi
  obtain ⟨wa, wb⟩ := mem_inter.mp hw
  have joins (v) (hv : v ∈ A ∪ B) : Joins D (A ∪ B) v w ∧ Joins D (A ∪ B) w v := by
    rcases mem_union.mp hv with h | h
    · exact ⟨Joins.mono (ha.2 v h w wa) subset_union_left,
        Joins.mono (ha.2 w wa v h) subset_union_left⟩
    · exact ⟨Joins.mono (hb.2 v h w wb) subset_union_right,
        Joins.mono (hb.2 w wb v h) subset_union_right⟩
  exact ⟨⟨w, mem_union_left _ wa⟩, fun u hu v hv ↦ (joins u hu).1.trans (joins v hv).2⟩

end GroupOptimization.GeneralDeltaIP.Packing
