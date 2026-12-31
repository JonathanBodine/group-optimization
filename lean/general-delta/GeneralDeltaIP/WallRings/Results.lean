import GeneralDeltaChallenges.DirectedPacking

/-!
# Disjoint live rows in a subdivided cylindrical wall

Use every path replacing a horizontal arc, including the split arc at
an interior crossing. Omit the final vertex of each path from its own
contribution. It occurs as the first vertex of a path leaving that nail.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset DirectedPaths LinkageWall

variable {V : Type} {D : Digraph V} {q : ℕ}

/-- Advance to the other half of a crossing, or to the next column. -/
private theorem horizontal (a : WallVert q) :
    ∃ b : WallVert q, b.1.1 = a.1.1 ∧ (CylindricalWall q).Adj a b := by
  obtain ⟨⟨i, j⟩, k⟩ := a
  by_cases h : k.val = lastHalf i
  · let t : Fin (2 * q) := ⟨(j.val + 1) % (2 * q), Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
    refine ⟨inNail (i, t), rfl, Or.inr ⟨Or.inl ⟨rfl, rfl⟩, ?_, rfl⟩⟩
    exact congrArg (fun u ↦ (⟨(i, j), u⟩ : WallVert q)) (Fin.ext h)
  · have hk : k.val < lastHalf i + 1 := k.isLt
    exact ⟨⟨(i, j), ⟨k.val + 1, by dsimp; omega⟩⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩

private theorem step (P : DirPath D) {x : V} (hx : x ∈ P.verts.dropLast) :
    ∃ y ∈ P.verts, D.Adj x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_dropLast]
  rw [List.length_dropLast] at hi
  have h : i + 1 < P.verts.length := by omega
  exact ⟨_, List.getElem_mem h, P.chain.getElem i h⟩

variable (W : WallSubdivision D q) {i j : Fin q}

private def ringSet (i : Fin q) : Set V := {x |
  ∃ a b : WallVert q, a.1.1 = i ∧ b.1.1 = i ∧
    ∃ e : (CylindricalWall q).Adj a b, x ∈ (W.arcPath e).verts.dropLast}

private theorem nail_mem {a : WallVert q} (ha : a.1.1 = i) :
    W.branch a ∈ ringSet W i := by
  obtain ⟨b, hb, e⟩ := horizontal a
  refine ⟨a, b, ha, hb.trans ha, e, ?_⟩
  have len := W.positiveLength e
  have pos : 0 < (W.arcPath e).verts.dropLast.length := by
    rw [List.length_dropLast]
    omega
  refine List.mem_iff_getElem.mpr ⟨0, pos, ?_⟩
  rw [List.getElem_dropLast, List.getElem_zero]
  exact (W.endpoints e).1

private theorem ring_step {x : V} (hx : x ∈ ringSet W i) :
    ∃ y ∈ ringSet W i, D.Adj x y := by
  obtain ⟨a, b, ha, hb, e, he⟩ := hx
  obtain ⟨y, hy, adj⟩ := step (W.arcPath e) he
  refine ⟨y, ?_, adj⟩
  rw [← List.dropLast_append_getLast (W.arcPath e).nonempty, List.mem_append,
    List.mem_singleton] at hy
  rcases hy with hy | hy
  · exact ⟨a, b, ha, hb, e, hy⟩
  rw [hy.trans (W.endpoints e).2]
  exact nail_mem W hb

private theorem classify {a b : WallVert q} {e : (CylindricalWall q).Adj a b}
    {x : V} (hx : x ∈ (W.arcPath e).verts.dropLast) :
    x = W.branch a ∨ x ∈ (W.arcPath e).verts.tail.dropLast := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  cases k with
  | zero =>
    left
    rw [List.getElem_dropLast, List.getElem_zero]
    exact (W.endpoints e).1
  | succ k =>
    right
    rw [← List.tail_dropLast]
    exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_tail]; omega, by simp⟩

private theorem ring_disjoint (hij : i ≠ j) : Disjoint (ringSet W i) (ringSet W j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, b, ha, _, e, he⟩ ⟨c, d, hc, _, f, hf⟩
  have ne : a ≠ c := fun eq ↦ hij (ha.symm.trans (eq ▸ hc))
  rcases classify W he with h | h <;> rcases classify W hf with k | k
  · exact ne (W.branch.injective (h.symm.trans k))
  · exact W.avoidsBranch f a (h ▸ k)
  · exact W.avoidsBranch e c (k ▸ h)
  · exact W.disjointInteriors e f (fun eq ↦ ne (congrArg Prod.fst eq)) h k

theorem wallRings : WallRings := by
  classical
  intro V _ _ q D hq W
  refine ⟨fun i ↦ (ringSet W i).toFinset, ?_, ?_⟩
  · intro i
    let a := inNail (i, (⟨0, by omega⟩ : Fin (2 * q)))
    refine ⟨⟨W.branch a, Set.mem_toFinset.mpr (nail_mem W rfl)⟩, ?_⟩
    intro x hx
    obtain ⟨y, hy, adj⟩ := ring_step W (Set.mem_toFinset.mp hx)
    exact ⟨y, Set.mem_toFinset.mpr hy, adj⟩
  · exact fun _ _ hij ↦ Set.disjoint_toFinset.mpr (ring_disjoint W hij)

end GroupOptimization.GeneralDeltaIP.Packing
