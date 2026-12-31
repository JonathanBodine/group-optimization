import GeneralDeltaChallenges.WireContraction

/-! # Edges and grounded paths under a quotient map

Each retained measurement projects in both orientations. The others
collapse, so forgetting them cannot lengthen a path to ground. In the
reverse direction each arc on nonfixed literals lifts to an arc.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

namespace Wiring.QuotientMap

variable {V U : Type} {N : ℕ} {D : Wiring V N} {F : Finset (Fin N)}
  {E : Wiring U F.card} {π : V → U} (q : D.QuotientMap F E π)

include q

private theorem project {x y : V} {i : Fin N} (edge : D.Goes i x y) :
    π x = π y ∨ ∃ j, E.Goes j (π x) (π y) := by
  by_cases hi : i ∈ F
  · have mem : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
    obtain ⟨j, rfl⟩ := mem
    right
    refine ⟨j, ?_⟩
    rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨(q.src j).symm, (q.dst j).symm⟩
    rw [q.rev, q.rev, q.dst, q.src]
    exact Or.inr ⟨rfl, rfl⟩
  left
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact q.pin i hi
  rw [q.rev, q.rev, q.pin i hi]

private theorem link {x y : V} {i : Fin N} (edge : D.Link i x y) :
    π x = π y ∨ ∃ j, E.Link j (π x) (π y) := by
  rcases edge with h | h
  · rcases q.project h with eq | ⟨j, hj⟩
    · exact Or.inl eq
    exact Or.inr ⟨j, Or.inl hj⟩
  rcases q.project h with eq | ⟨j, hj⟩
  · exact Or.inl eq.symm
  exact Or.inr ⟨j, Or.inr hj⟩

theorem rooted {x : V} {k : ℕ} (path : D.Rooted k x) :
    ∃ n ≤ k, E.Rooted n (π x) := by
  induction path with
  | root fixed => exact ⟨0, le_rfl, .root (by rw [← q.rev, fixed])⟩
  | step edge _ ih =>
    obtain ⟨n, le, tail⟩ := ih
    rcases q.link edge with eq | ⟨j, hj⟩
    · exact ⟨n, Nat.le_succ_of_le le, eq.symm ▸ tail⟩
    exact ⟨n + 1, Nat.succ_le_succ le, .step hj tail⟩

theorem nonfixed {x : V} (ne : E.rev (π x) ≠ π x) : D.rev x ≠ x :=
  fun eq ↦ ne ((q.rev x).symm.trans (congrArg π eq))

private theorem lift_arc {u v : U} (edge : E.Arc u v) :
    ∃ x y, π x = u ∧ π y = v ∧ D.Arc x y := by
  obtain ⟨hu, hv, j, hj⟩ := edge
  let i := F.orderEmbOfFin rfl j
  have step : ∃ x y, π x = u ∧ π y = v ∧ D.Goes i x y := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, q.src j, q.dst j, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨D.rev (D.dst i), D.rev (D.src i), (q.rev _).trans (congrArg E.rev (q.dst j)),
      (q.rev _).trans (congrArg E.rev (q.src j)), Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨x, y, rfl, rfl, goes⟩ := step
  exact ⟨x, y, rfl, rfl, q.nonfixed hu, q.nonfixed hv, i, goes⟩

theorem lift_adj {u v : U} (edge : E.graph.adj u v) :
    ∃ x y, π x = u ∧ π y = v ∧ D.graph.adj x y := by
  rcases edge with arc | arc
  · obtain ⟨x, y, hx, hy, h⟩ := q.lift_arc arc
    exact ⟨x, y, hx, hy, Or.inl h⟩
  obtain ⟨x, y, hx, hy, h⟩ := q.lift_arc arc
  exact ⟨y, x, hy, hx, Or.inr h⟩

end Wiring.QuotientMap

theorem wireGround : WireGround := by
  intro V U N A D F E π q ground u
  obtain ⟨x, rfl⟩ := q.onto u
  obtain ⟨k, le, path⟩ := ground x
  obtain ⟨n, len, lifted⟩ := q.rooted path
  exact ⟨n, len.trans le, lifted⟩

end GroupOptimization.GeneralDeltaIP.Gain
