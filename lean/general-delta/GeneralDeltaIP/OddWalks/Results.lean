import GeneralDeltaIP.OddWalks.Basic

/-! # Packing odd walks and coloring the remainder

Select a common representative for the vertices reachable from each
vertex. Equal parities at adjacent vertices would give an odd walk
back to the starting point through their common representative.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

theorem bipartition : Bipartition := by
  intro V _ G A noOdd
  by_cases h : Nonempty V
  · let reach := fun x y ↦ ∃ b l, Walk G A 0 x y b l
    let root := fun x ↦ Classical.epsilon (reach x)
    let color := fun x ↦ Classical.epsilon (fun b ↦ ∃ l, Walk G A 0 x (root x) b l)
    have path (x) (hx : x ∈ A) : ∃ l, Walk G A 0 x (root x) (color x) l := by
      have ex : ∃ y, reach x y := ⟨x, false, 0, .nil hx⟩
      exact Classical.epsilon_spec (show reach x (root x) from Classical.epsilon_spec ex)
    refine ⟨color, ?_⟩
    intro x hx y hy e eq
    have same : root x = root y := by
      apply congrArg Classical.epsilon
      funext z
      apply propext
      constructor
      · rintro ⟨b,l,t⟩
        exact ⟨_,_,.step hy (G.sym e) t⟩
      rintro ⟨b,l,t⟩
      exact ⟨_,_,.step hx e t⟩
    obtain ⟨_,p⟩ := path x hx
    obtain ⟨_,q⟩ := path y hy
    rw [same, eq] at p
    have closed := Walk.step hx e (q.append p.reverse)
    rw [show (color y ^^ color y) = false by cases color y <;> rfl] at closed
    exact noOdd ⟨x,_,closed⟩
  exact ⟨fun _ ↦ false, fun x ↦ (h ⟨x⟩).elim⟩

variable {V : Type} {G : Graph V} {A : Finset V} {r : ℕ}

theorem Pack.peel (h : Pack G A (r+1)) (B : Finset V) (sub : B ⊆ A) (odd : Odd G B) :
    Pack G (A \ B) r := by
  intro m C inside dis cycles
  have sep (i : Fin m) : Disjoint (C i) B :=
    disjoint_left.mpr fun _ hx ↦ (mem_sdiff.mp (inside i hx)).2
  refine Nat.le_of_succ_le_succ (h (Fin.cons B C) ?_ ?_ ?_)
  · intro i
    cases i using Fin.cases with
    | zero => exact sub
    | succ i => simpa using (inside i).trans sdiff_subset
  · intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (ne rfl).elim
    · exact (sep _).symm
    · exact sep _
    · exact dis (fun eq ↦ ne (congrArg Fin.succ eq))
  · intro i
    cases i using Fin.cases with
    | zero => exact odd
    | succ i => simpa using cycles i

theorem Pack.no_odd (h : Pack G A 0) : ¬ Odd G A := by
  intro odd
  exact Nat.not_succ_le_zero 0 (h (fun _ : Fin 1 ↦ A) (fun _ ↦ Subset.rfl)
    (fun i j ne ↦ (ne (Subsingleton.elim i j)).elim) (fun _ ↦ odd))

end GroupOptimization.GeneralDeltaIP.Stable
