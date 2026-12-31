import GeneralDeltaChallenges.TrackContacts
import GeneralDeltaIP.Center.Results

/-! # Reaching a center from both ends of a surviving path -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Access

open Finset DirectedPaths
open scoped Classical

variable {U : Type} {D : Digraph U}

private theorem join (p q : DirWalk D) (same : p.finish = q.start) :
    ∃ w : DirWalk D, w.start = p.start ∧ w.finish = q.finish ∧
      ∀ v, v ∈ w.verts ↔ v ∈ p.verts ∨ v ∈ q.verts := by
  let M := p.verts.dropLast
  have left : M ++ [q.start] = p.verts := by
    rw [← same]
    exact List.dropLast_append_getLast _
  have right : [q.start] ++ q.verts.tail = q.verts := List.cons_head_tail q.nonempty
  have ne : M ++ q.verts ≠ [] := by simp [q.nonempty]
  have chain : (M ++ q.verts).IsChain D.Adj := by
    have ch := List.IsChain.append_overlap (l₁ := M) (l₂ := [q.start]) (l₃ := q.verts.tail)
      (R := D.Adj) (by rw [left]; exact p.chain) (by rw [right]; exact q.chain) (by simp)
    simpa only [List.append_assoc, right] using ch
  refine ⟨⟨_, ne, chain⟩, ?_, List.getLast_append_of_ne_nil ne q.nonempty, ?_⟩
  · change (M ++ q.verts).head ne = p.verts.head _
    apply Option.some.inj
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, ← left]
    cases M <;> simp [DirWalk.start, List.head?_eq_some_head q.nonempty]
  intro v
  change v ∈ M ++ q.verts ↔ _
  rw [← left, List.mem_append, List.mem_append, List.mem_singleton]
  have mem : q.start ∈ q.verts := List.head_mem _
  grind

variable {I V : Type} {f : I → Dart V} {R X : Finset V} {G : Digraph (State V)}
    {T : Finset (State V)}

theorem through (sub : G ≤ inside f R) (center : Center f (R \ X) T)
    (p : DirPath G) (inward : ∃ x ∈ T, WalkAvoiding G x p.start (both X))
    (outward : ∃ y ∈ T, WalkAvoiding G p.finish y (both X))
    (safe : p.toDirWalk.Avoids (both X)) : ∀ v ∈ p.verts, v ∈ T := by
  obtain ⟨x, hx, a, first, ha, avoidA⟩ := inward
  obtain ⟨y, hy, b, hb, last, avoidB⟩ := outward
  obtain ⟨w, left, right, mem⟩ := join a p.toDirWalk ha
  obtain ⟨L, source, sink, vertices⟩ := join w b (right.trans hb.symm)
  have initial : L.start ∈ T := by rwa [source, left, first]
  have final : L.finish ∈ T := by rwa [sink, last]
  have insideR : ∀ v ∈ L.verts, v.1 ∈ R := by
    apply L.chain.induction (fun v ↦ v.1 ∈ R) L.verts (fun _ _ e _ ↦ (sub e).2.1)
    exact fun _ ↦ (mem_sdiff.mp (sites_sub.mp center.sub initial |> in_both.mp)).1
  have live (v) (hv : v ∈ L.verts) : v.1 ∈ R \ X := by
    refine mem_sdiff.mpr ⟨insideR _ hv, fun hit ↦ ?_⟩
    have lost : v ∈ both X := in_both.mpr hit
    rw [vertices, mem] at hv
    exact hv.elim (fun h ↦ h.elim (fun h ↦ avoidA v h lost) (fun h ↦ safe v h lost))
      (fun h ↦ avoidB v h lost)
  intro v hv
  exact center.between L.verts (L.chain.imp fun _ _ h ↦ (sub h).2.2)
    L.nonempty live initial final _ ((vertices v).mpr (Or.inl ((mem v).mpr (Or.inr hv))))

end GroupOptimization.GeneralDeltaIP.Flow.Access
