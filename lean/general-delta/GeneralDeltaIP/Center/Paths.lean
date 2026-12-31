import GeneralDeltaIP.CriticalLift.Sites

/-! # Adding a directed chain between two vertices of a strong set

A vertex on the chain reaches its end, and can be reached from the
start. Propagation along the chain uses simple paths, truncating an
existing path if the next vertex occurs earlier.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Center

open Finset Packing BrambleWall DirectedPaths
open scoped Classical

variable {V : Type} {D : Digraph V} {A : Finset V} {x y z : V}

private def Reaches (D : Digraph V) (A : Finset V) (x y : V) : Prop :=
  ∃ p : DirPath D, p.start = x ∧ p.finish = y ∧ ∀ v ∈ p.verts, v ∈ A

private theorem step (reach : Reaches D A x y) (e : D.Adj y z) (hz : z ∈ A) :
    Reaches D A x z := by
  obtain ⟨p, rfl, rfl, inside⟩ := reach
  by_cases seen : z ∈ p.verts
  · obtain ⟨s, t, eq⟩ := List.append_of_mem seen
    have pre : s ++ [z] <+: p.verts := ⟨t, by simp [eq]⟩
    refine ⟨⟨⟨s ++ [z], by simp, p.chain.prefix pre⟩, pre.nodup p.nodup⟩, ?_,
      List.getLast_append_singleton s, fun w hw ↦ inside w (pre.subset hw)⟩
    change (s ++ [z]).head _ = p.verts.head _
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, eq]
    cases s <;> simp
  have ch : (p.verts ++ [z]).IsChain D.Adj := by
    apply p.chain.append (by simp)
    simpa [List.getLast?_eq_some_getLast p.nonempty, DirPath.finish, DirWalk.finish] using e
  have nd := List.nodup_append'.mpr
    (show p.verts.Nodup ∧ [z].Nodup ∧ p.verts.Disjoint [z] from
      ⟨p.nodup, by simp, by simpa using seen⟩)
  refine ⟨⟨⟨_, by simp, ch⟩, nd⟩, List.head_append_of_ne_nil p.nonempty,
    List.getLast_append_singleton _, ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact inside _ h
  rwa [List.mem_singleton.mp h]

private theorem along {L : List V} (chain : L.IsChain D.Adj) (ne : L ≠ [])
    (inside : ∀ v ∈ L, v ∈ A) (start : Reaches D A x (L.head ne)) :
    ∀ v ∈ L, Reaches D A x v := by
  have ch : L.IsChain (fun u v ↦ D.Adj u v ∧ v ∈ A) :=
    chain.imp_of_mem_imp fun _ v _ hv e ↦ ⟨e, inside v hv⟩
  exact ch.induction (Reaches D A x) L (fun _ _ e h ↦ step h e.1 e.2) (fun _ ↦ start)

private theorem backwards {L : List V} (chain : L.IsChain D.Adj) (ne : L ≠ [])
    (P : V → Prop) (endpt : P (L.getLast ne))
    (prev : ∀ u ∈ L, ∀ v ∈ L, D.Adj u v → P v → P u) :
    ∀ v ∈ L, P v := by
  have ch : L.reverse.IsChain (fun v u ↦ u ∈ L ∧ v ∈ L ∧ D.Adj u v) :=
    List.isChain_reverse.mpr (chain.imp_of_mem_imp fun _ _ hu hv e ↦ ⟨hu, hv, e⟩)
  intro v hv
  exact ch.induction P L.reverse (fun a b e ↦ prev b e.1 a e.2.1 e.2.2)
    (fun _ ↦ by rwa [List.head_reverse]) v (List.mem_reverse.mpr hv)

theorem add_chain [DecidableEq V] (strong : SimpleIsStronglyConnectedSet D A) (live : Live D A)
    {L : List V} (chain : L.IsChain D.Adj) (ne : L ≠ [])
    (first : L.head ne ∈ A) (last : L.getLast ne ∈ A) :
    SimpleIsStronglyConnectedSet D (A ∪ L.toFinset) ∧ Live D (A ∪ L.toFinset) := by
  let B := A ∪ L.toFinset
  have sub : A ⊆ B := subset_union_left
  have mem (v) (hv : v ∈ L) : v ∈ B := mem_union_right _ (List.mem_toFinset.mpr hv)
  have some : B.Nonempty := ⟨_, sub first⟩
  refine ⟨⟨some, ?_⟩, ⟨some, ?_⟩⟩
  · intro x hx
    have refl : Reaches D B x x :=
      ⟨⟨⟨[x], by simp, by simp⟩, by simp⟩, rfl, rfl, by simpa [B] using hx⟩
    have enter : ∃ a ∈ A, Reaches D B x a := by
      rcases mem_union.mp hx with ha | hl
      · exact ⟨x, ha, refl⟩
      have tail := backwards chain ne (fun v ↦ Reaches D B x v → Reaches D B x (L.getLast ne))
        (fun h ↦ h) (fun _ _ v hv edge next prev ↦ next (step prev edge (mem v hv)))
      exact ⟨_, last, tail x (List.mem_toFinset.mp hl) refl⟩
    obtain ⟨a, ha, path⟩ := enter
    have reach (v) (hv : v ∈ A) : Reaches D B x v := by
      obtain ⟨p, start, finish, inside⟩ := strong.2 a ha v hv
      rw [← start] at path
      rw [← finish]
      exact along p.chain p.nonempty (fun w hw ↦ sub (inside w hw)) path _ (List.getLast_mem _)
    intro y hy
    rcases mem_union.mp hy with ha | hl
    · exact reach _ ha
    exact along chain ne mem (reach _ first) y (List.mem_toFinset.mp hl)
  have next (a) (ha : a ∈ A) : ∃ y ∈ B, D.Adj a y := by
    obtain ⟨y, hy, e⟩ := live.2 a ha
    exact ⟨y, sub hy, e⟩
  intro v hv
  rcases mem_union.mp hv with ha | hl
  · exact next _ ha
  exact backwards chain ne (fun u ↦ ∃ y ∈ B, D.Adj u y) (next _ last)
    (fun _ _ y hy e _ ↦ ⟨y, mem y hy, e⟩) v (List.mem_toFinset.mp hl)

end GroupOptimization.GeneralDeltaIP.Flow.Center
