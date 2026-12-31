import GeneralDeltaChallenges.CriticalLift

/-! # Strong connectivity and liveness under sign reversal

Map a simple path to the mates in reverse order. This keeps the
path simple and directed. For liveness, use the first arc on a path
from a reversed vertex to the mate of an original successor.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Packing BrambleWall DirectedPaths
open scoped Classical

variable {V I : Type} {f : I → Dart V} {S : Finset (State V)}

private theorem mate_inj : Function.Injective (mate (V := V)) :=
  Function.LeftInverse.injective (g := mate) (by intro x; simp [mate])

private theorem reverse_edge {x y} (edge : (directed f).Adj x y) :
    (directed f).Adj (mate y) (mate x) := by
  obtain ⟨i, step⟩ := edge
  refine ⟨i, ?_⟩
  rcases step with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  exact Or.inl (by simp [mate])

theorem mate_strong (h : SimpleIsStronglyConnectedSet (directed f) S) :
    SimpleIsStronglyConnectedSet (directed f) (S.image mate) := by
  refine ⟨h.1.image _, ?_⟩
  intro u hu v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  obtain ⟨p, rfl, rfl, inside⟩ := h.2 y hy x hx
  have chain : (p.verts.reverse.map mate).IsChain (directed f).Adj := by
    rw [List.isChain_map, List.isChain_reverse]
    exact p.chain.imp_of_mem_imp (fun _ _ _ _ e ↦ reverse_edge e)
  have nd : (p.verts.reverse.map mate).Nodup :=
    List.Nodup.map mate_inj (by simpa using p.nodup)
  let q : DirPath (directed f) := ⟨⟨_, by simp [p.nonempty], chain⟩, nd⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · change (p.verts.reverse.map mate).head _ = _
    rw [List.head_map, List.head_reverse]
    rfl
  · change (p.verts.reverse.map mate).getLast _ = _
    rw [List.getLast_map, List.getLast_reverse]
    rfl
  intro w hw
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
  exact mem_image_of_mem _ (inside z (List.mem_reverse.mp hz))

private theorem first_edge {D : Digraph V} (p : DirPath D) (ne : p.start ≠ p.finish) :
    ∃ y ∈ p.verts, D.Adj p.start y := by
  obtain ⟨⟨L, nonempty, chain⟩, _⟩ := p
  match L with
  | [] => exact (nonempty rfl).elim
  | [_] => exact (ne rfl).elim
  | _ :: y :: _ => exact ⟨y, by simp, (List.isChain_cons_cons.mp chain).1⟩

theorem mate_live (h : SimpleIsStronglyConnectedSet (directed f) S)
    (live : Live (directed f) S) : Live (directed f) (S.image mate) := by
  have strong := mate_strong h
  refine ⟨strong.1, ?_⟩
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, edge⟩ := live.2 x hx
  by_cases eq : x = y
  · subst y
    exact ⟨_, mem_image_of_mem _ hx, reverse_edge edge⟩
  obtain ⟨p, start, finish, inside⟩ := strong.2 _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  obtain ⟨z, hz, adj⟩ := first_edge p (by rw [start, finish]; exact mate_inj.ne eq)
  exact ⟨z, inside z hz, start ▸ adj⟩

end GroupOptimization.GeneralDeltaIP.Flow
