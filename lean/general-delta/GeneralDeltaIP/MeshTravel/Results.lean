import GeneralDeltaChallenges.Mesh
import GeneralDeltaIP.Connections.Results

/-! # Travel along intervals of the mesh

Each forward step uses its destination cell. In the mate reading
a step back up the column avoids the root it leaves. Consequently
the first cell of that trip need only be available off its root.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.Mesh

open DirectedPaths

private theorem interval {n : ℕ} {i k : Fin n} (le : i ≤ k)
    (P : Fin n → Prop) (start : P i)
    (next : ∀ r s, i ≤ r → s ≤ k → r.val + 1 = s.val → P r → P s) : P k := by
  suffices ∀ x : Fin n, i ≤ x → x ≤ k → P x from this k le le_rfl
  intro x low high
  induction hx : x.val generalizing x with
  | zero =>
    have eq : x = i := by omega
    exact eq.symm ▸ start
  | succ a ih =>
    by_cases eq : x = i
    · exact eq.symm ▸ start
    let r : Fin n := ⟨a, by omega⟩
    have hr : r.val = a := rfl
    have left : i ≤ r := by omega
    exact next r x left high hx.symm (ih r left (by omega) hr)

variable {I V : Type} {f : I → Dart V} {h w : ℕ}

theorem down (M : Mesh f h w) {i k : Fin h} {j : Fin w} {A : Set V}
    (le : i ≤ k) (ok : ∀ r, i < r → r ≤ k → M.cell (r,j) ⊆ A) :
    Transit f A (M.root (i,j)) (M.root (k,j)) := by
  apply interval le (fun x ↦ Transit f A (M.root (i,j)) (M.root (x,j))) .refl
  intro r s lo hi adj path
  have e : (lattice h w).Adj (r,j) (s,j) := Or.inl ⟨rfl, adj⟩
  exact path.trans (move_mono (M.step e) (ok s (by omega) hi))

theorem across (M : Mesh f h w) {i : Fin h} {j l : Fin w} {A : Set V}
    (dir : (i.val % 2 = 0 ∧ j ≤ l) ∨ (i.val % 2 = 1 ∧ l ≤ j))
    (ok : ∀ t, M.cell (i,t) ⊆ A) : Transit f A (M.root (i,j)) (M.root (i,l)) := by
  rcases dir with ⟨even, le⟩ | ⟨odd, le⟩
  · apply interval le (fun x ↦ Transit f A (M.root (i,j)) (M.root (i,x))) .refl
    intro r s _ _ adj path
    have e : (lattice h w).Adj (i,r) (i,s) :=
      Or.inr (Or.inl ⟨rfl, trivial, Or.inl ⟨even, adj⟩⟩)
    exact path.trans (move_mono (M.step e) (ok s))
  apply interval le (fun x ↦ Transit f A (M.root (i,x)) (M.root (i,l))) .refl
  intro r s _ _ adj path
  have e : (lattice h w).Adj (i,s) (i,r) :=
    Or.inr (Or.inl ⟨rfl, trivial, Or.inr ⟨odd, adj⟩⟩)
  exact (move_mono (M.step e) (ok r)).trans path

theorem up (M : Mesh f h w) {i k : Fin h} {j : Fin w} {A : Set V}
    (le : i ≤ k) (ok : ∀ r, i ≤ r → r < k → M.cell (r,j) ⊆ A)
    (before : M.cell (k,j) \ {(M.root (k,j)).1} ⊆ A) :
    Transit f A (mate (M.root (k,j))) (mate (M.root (i,j))) := by
  apply interval le (fun x ↦ Transit f A (mate (M.root (x,j))) (mate (M.root (i,j)))) .refl
  intro r s lo hi adj path
  have e : (lattice h w).Adj (r,j) (s,j) := Or.inl ⟨rfl, adj⟩
  refine (move_mono (M.retreat e) ?_).trans path
  exact Set.insert_subset (ok r lo (by omega) (M.mem _)) (by
    rcases hi.eq_or_lt with rfl | lt
    · exact before
    exact Set.sdiff_subset.trans (ok s (by omega) lt))

end GroupOptimization.GeneralDeltaIP.Flow.Mesh
