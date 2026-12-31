import GeneralDeltaChallenges.Mirror

/-! # Walks and balls in the two sheets

Reversing a walk preserves its length. On a stable set one can also
flip all its vertices, preserving the order of the endpoints. Both
operations descend to bounded reachability.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Mirror

open Finset
open scoped Classical

variable {V : Type} {G : Mirror V} {S T : Finset V} {r s : ℕ} {u v w : V}

@[simp] theorem rev_rev (G : Mirror V) (v : V) : G.rev (G.rev v) = v := G.inv v

theorem Stable.univ (G : Mirror V) [Fintype V] : G.Stable univ :=
  fun _ _ ↦ mem_univ _

namespace Walk

theorem left (p : G.Walk S r u v) : u ∈ S := by
  cases p with
  | here hv => exact hv
  | step hu _ _ => exact hu

theorem right (p : G.Walk S r u v) : v ∈ S := by
  induction p with
  | here hv => exact hv
  | step _ _ _ ih => exact ih

theorem mono (p : G.Walk S r u v) (h : S ⊆ T) : G.Walk T r u v := by
  induction p with
  | here hv => exact .here (h hv)
  | step hu e _ ih => exact .step (h hu) e ih

theorem flip (p : G.Walk S r u v) (h : G.Stable S) : G.Walk S r (G.rev u) (G.rev v) := by
  induction p with
  | here hv => exact .here (h _ hv)
  | step hu e _ ih => exact .step (h _ hu) (G.flip e) ih

theorem trans (p : G.Walk S r u v) (q : G.Walk S s v w) : G.Walk S (r+s) u w := by
  induction p with
  | here _ => rwa [Nat.zero_add]
  | step hu e _ ih =>
    rw [Nat.succ_add]
    exact .step hu e (ih q)

theorem symm (p : G.Walk S r u v) : G.Walk S r v u := by
  induction p with
  | here hv => exact .here hv
  | step hu e tail ih => exact ih.trans (.step tail.left (G.symm e) (.here hu))

end Walk

namespace Near

theorem left (p : G.Near S r u v) : u ∈ S := by
  obtain ⟨_, _, walk⟩ := p
  exact walk.left

theorem right (p : G.Near S r u v) : v ∈ S := by
  obtain ⟨_, _, walk⟩ := p
  exact walk.right

theorem mono (p : G.Near S r u v) (h : S ⊆ T) (le : r ≤ s) : G.Near T s u v := by
  obtain ⟨k, hk, walk⟩ := p
  exact ⟨k, hk.trans le, walk.mono h⟩

theorem flip (p : G.Near S r u v) (h : G.Stable S) : G.Near S r (G.rev u) (G.rev v) := by
  obtain ⟨k, hk, walk⟩ := p
  exact ⟨k, hk, walk.flip h⟩

theorem trans (p : G.Near S r u v) (q : G.Near S s v w) : G.Near S (r+s) u w := by
  obtain ⟨j, hj, first⟩ := p
  obtain ⟨k, hk, last⟩ := q
  exact ⟨j+k, Nat.add_le_add hj hk, first.trans last⟩

theorem symm (p : G.Near S r u v) : G.Near S r v u := by
  obtain ⟨k, hk, walk⟩ := p
  exact ⟨k, hk, walk.symm⟩

end Near

theorem mem_ball : v ∈ G.ball S r u ↔ G.Near S r u v :=
  ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨h.right, h⟩⟩

theorem Short.mono (p : G.Short S r) (h : S ⊆ T) (le : r ≤ s) : G.Short T s := by
  obtain ⟨v, ne, near⟩ := p
  exact ⟨v, ne, near.mono h le⟩

theorem Bad.mono (p : G.Bad S) (h : S ⊆ T) : G.Bad T := by
  obtain ⟨r, short⟩ := p
  exact ⟨r, short.mono h le_rfl⟩

end GroupOptimization.GeneralDeltaIP.Gain.Mirror
