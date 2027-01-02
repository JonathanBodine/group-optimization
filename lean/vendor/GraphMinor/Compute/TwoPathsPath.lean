-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Compute.TwoPathsSweepLoop

/-!
# The `C`-path of lines 2 and 5 of Algorithm 5.1

After the sweep (`TwoPathsSweepLoop.lean`) we either know that no `C`-path joins two vertices of
`C` that are apart, or we hold two such vertices `x` and `y` and know that a `C`-path joins them.

* `not_isCrossed_of_sweep`: in the first case `C` is crossless, since a crossing contains a
  `C`-path between two vertices that are apart (`exists_tPath_of_isCrossed`).
* `pathProg`: in the second case it writes a `C`-path from `x` to `y` in array `aPath`. It runs one
  search from `x` in which `C` is forbidden and `y` is the only target, then records `y` as a child
  of the vertex that saw it and traces the parents back from `y`.
-/

@[expose] public section

namespace GraphMinor.Compute.TwoPaths

open SimpleGraph GraphMinor.HP25

variable {n : ℕ}

/-! ### No pair means no crossing -/

/-! ### Adding the target to the parents -/

/-- A vertex `y` that was not reached, seen from the reached vertex `u`, can be added at the end of
the reached list with parent `u`. -/
theorem ParentOK.snoc {G : SimpleGraph (Fin n)} {src items : List ℕ} {p : Fin n → ℕ}
    (hp : ParentOK G src items p) {y u : Fin n} (hy : y.1 ∉ items) (hys : y.1 ∉ src)
    (hu : u.1 ∈ items) (hadj : G.Adj u y) :
    ParentOK G src (items ++ [y.1]) (Function.update p y u.1) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · have hxy : x ≠ y := fun e => hy (e ▸ hx)
    rw [Function.update_of_ne hxy]
    obtain ⟨h1, h2⟩ := hp x hx
    refine ⟨h1, h2.imp id fun ⟨u', hpu, hu', hidx, hadj'⟩ => ⟨u', hpu, List.mem_append_left _ hu',
      ?_, hadj'⟩⟩
    rw [List.idxOf_append_of_mem hu', List.idxOf_append_of_mem hx]; exact hidx
  · have hxy : x = y := Fin.ext (by simpa using hx)
    subst hxy
    refine ⟨fun h => absurd h hys, Or.inr ⟨u, by simp, List.mem_append_left _ hu, ?_, hadj⟩⟩
    rw [List.idxOf_append_of_mem hu, List.idxOf_append_of_notMem hy]
    simp only [List.idxOf_cons_self, add_zero]
    exact List.idxOf_lt_length_of_mem hu

/-! ### The program -/

end GraphMinor.Compute.TwoPaths
