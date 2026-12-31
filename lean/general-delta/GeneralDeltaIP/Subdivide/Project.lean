import GeneralDeltaChallenges.Subdivide
import GeneralDeltaIP.Mirror.Basic

/-!
# Projecting walks through a subdivision

At an old vertex, consume either one old edge or two edges through
a fresh vertex. In the latter case the projected endpoints may agree.
A walk from a fresh vertex to its reverse can first be shifted to an
old neighbor by appending the reversed-sign copy of its first edge.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Mirror.Subdivision

variable {V U : Type} {G : Mirror V} {J : Mirror U} {f : V → U}
  {S : Finset U} {n : ℕ}

private theorem uncons {x y : U} (p : J.Walk S n x y) :
    x = y ∨ ∃ m < n, ∃ z, J.adj x z ∧ J.Walk S m z y := by
  cases p with
  | here => exact Or.inl rfl
  | step _ edge tail => exact Or.inr ⟨_, Nat.lt_succ_self _, _, edge, tail⟩

private theorem old_start (sub : G.Subdivision J f) (stable : J.Stable S) (bad : J.Bad S) :
    ∃ v : V, G.rev v ≠ v ∧ ∃ m, J.Walk S m (f v) (f (G.rev v)) := by
  obtain ⟨_, x, ne, n, _, p⟩ := bad
  by_cases old : x ∈ Set.range f
  · obtain ⟨v, rfl⟩ := old
    exact ⟨v, fun eq ↦ ne ((sub.2.1 v).symm.trans (congrArg f eq)), n,
      by rwa [sub.2.1]⟩
  obtain ⟨m, _, z, edge, tail⟩ := (uncons p).resolve_left ne.symm
  obtain ⟨v, rfl⟩ := sub.2.2.2.1 _ _ old edge
  have nz := J.free (J.symm edge)
  refine ⟨v, fun eq ↦ nz ((sub.2.1 v).symm.trans (congrArg f eq)), m+1, ?_⟩
  rw [sub.2.1]
  exact tail.trans (.step tail.right (J.flip edge) (.here (stable _ tail.left)))

variable [Fintype V]

def pull (f : V → U) (S : Finset U) := univ.filter fun v ↦ f v ∈ S

theorem mem_pull {v : V} : v ∈ pull f S ↔ f v ∈ S := by simp [pull]

theorem project (sub : G.Subdivision J f) {u v : V} (p : J.Walk S n (f u) (f v)) :
    ∃ m, G.Walk (pull f S) m u v := by
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    have hu := mem_pull.mpr p.left
    rcases uncons p with eq | ⟨k, lt, x, edge, tail⟩
    · exact ⟨0, sub.1 eq ▸ Walk.here hu⟩
    by_cases old : x ∈ Set.range f
    · obtain ⟨w, rfl⟩ := old
      obtain ⟨m, path⟩ := ih k lt tail
      exact ⟨m+1, .step hu (sub.2.2.1 u w edge) path⟩
    obtain ⟨j, small, y, adj, rest⟩ := (uncons tail).resolve_left (fun eq ↦ old ⟨v, eq.symm⟩)
    obtain ⟨w, rfl⟩ := sub.2.2.2.1 _ _ old adj
    obtain ⟨m, path⟩ := ih j (small.trans lt) rest
    rcases sub.2.2.2.2 _ old u w (J.symm edge) adj with rfl | step
    · exact ⟨m, path⟩
    exact ⟨m+1, .step hu step path⟩

theorem pull_bad (sub : G.Subdivision J f) (stable : J.Stable S) (bad : J.Bad S) :
    G.Stable (pull f S) ∧ G.Bad (pull f S) := by
  obtain ⟨v, ne, _, path⟩ := old_start sub stable bad
  obtain ⟨m, p⟩ := sub.project path
  refine ⟨?_, m, v, ne, m, le_rfl, p⟩
  intro w hw
  rw [mem_pull, sub.2.1]
  exact stable _ (mem_pull.mp hw)

end Mirror.Subdivision

end GroupOptimization.GeneralDeltaIP.Gain
