module

public import GroupOptimization.Digraph.FenceClosure
import all GroupOptimization.Digraph.FenceClosure

/-! # Ordered tracks with prescribed boundary vertices

This adapts the construction of `FenceClosure.trackModel` from
`GroupOptimization.Digraph.FenceClosure`. We use its entry and exit
columns directly, keeping the whole interval traversed in each row.
The first and last rows are reserved for the prescribed terminals.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open Relation DirectedPaths FenceClosure Finset

private theorem separated {m n d : ℕ} (a b : Fin d → Fin n)
    (ha : StrictMono a) (hb : StrictMono b) (hm : 4*d + 2 ≤ m)
    (r : Fin m) {i j : Fin d} (lt : i < j) :
    max (inputCol a b m r i) (outputCol a b m r i) <
      min (inputCol a b m r j) (outputCol a b m r j) := by
  have left : (a i).val < (a j).val := ha lt
  have right : (b i).val < (b j).val := hb lt
  have := rank_le ha j
  have := rank_le hb j
  have := rank_le ha i
  have := rank_le hb i
  unfold inputCol outputCol
  by_cases top : r.val < 2*d
  · have lo (k : Fin d) : r.val < m-2-2*k.val := by omega
    simp only [not_le.mpr (lo _), not_lt.mpr (lo _).le, ite_false]
    split_ifs <;> omega
  have lo (k : Fin d) : 2*k.val+1 < r.val := by omega
  simp only [not_le.mpr (lo _), not_lt.mpr (lo _).le, ite_false]
  split_ifs <;> omega

public theorem orderedTracks {m n d : ℕ} (a b : Fin d → Fin n) (ha : StrictMono a)
    (hb : StrictMono b) (hm : 4*d + 2 ≤ m) (even : m % 2 = 0) :
    ∃ A : Fin d → Set (Fin m × Fin n), Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      ∀ i, (⟨0,by omega⟩,a i) ∈ A i ∧
        Route (FenceClosure.Board m n (fun _ ↦ True) (fun _ _ ↦ False)) (A i)
          (⟨0,by omega⟩,a i) (⟨m-1,by omega⟩,b i) ∧
        (∀ x ∈ A i, x.1.val = 0 → x.2 = a i) ∧
        (∀ x ∈ A i, x.1.val = m-1 → x.2 = b i) := by
  let A (i : Fin d) : Set (Fin m × Fin n) := {x |
    min (inputCol a b m x.1 i) (outputCol a b m x.1 i) ≤ x.2.val ∧
    x.2.val ≤ max (inputCol a b m x.1 i) (outputCol a b m x.1 i)}
  refine ⟨A, ?_, fun i ↦ ?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (separated a b ha hb hm x.1 lt).not_ge (hj.1.trans hi.2)
    exact (separated a b ha hb hm x.1 gt).not_ge (hi.1.trans hj.2)
  let G := FenceClosure.Board m n (fun _ ↦ True) (fun _ _ ↦ False)
  have amin := rank_le ha i
  have bmin := rank_le hb i
  let ent (r : Fin m) : Fin n := ⟨inputCol a b m r i, by unfold inputCol; split_ifs <;> omega⟩
  let out (r : Fin m) : Fin n := ⟨outputCol a b m r i, by unfold outputCol; split_ifs <;> omega⟩
  let first : Fin m := ⟨0, by omega⟩
  let last : Fin m := ⟨m-1, by omega⟩
  have across (r : Fin m) : Route G (A i) (r, ent r) (r, out r) := by
    apply boardAcross r trivial
    · simp only [Fin.ext_iff, Fin.le_iff_val_le_val, ent, out, inputCol, outputCol]
      split_ifs <;> omega
    exact fun _ lo hi ↦ ⟨lo, hi⟩
  have down : Route G (A i) (first, out first) (last, out last) := by
    apply along (fun r ↦ (r, out r)) (show first ≤ last from Nat.zero_le _)
    intro r s _ _ step
    have link : out r = ent s := by
      apply Fin.ext
      dsimp only [out, ent, outputCol, inputCol]
      split_ifs <;> omega
    exact (ReflTransGen.single ⟨Or.inl ⟨link, step⟩,
      show (s, ent s) ∈ A i from ⟨min_le_left .., le_max_left ..⟩⟩).trans (across s)
  have top : out first = a i := by simp [out, first, outputCol]
  have bottom : out last = b i := by
    apply Fin.ext
    dsimp only [out, last, outputCol]
    split_ifs <;> omega
  rw [top, bottom] at down
  refine ⟨?_, down, ?_, ?_⟩
  · simp [A, inputCol, outputCol]
  · intro x mem eq
    simp [A, eq, inputCol, outputCol] at mem
    exact Fin.ext (le_antisymm mem.2 mem.1)
  intro x mem eq
  apply Fin.ext
  simp only [A, Set.mem_ofPred_eq, inputCol, outputCol] at mem
  split_ifs at mem <;> omega

end GroupOptimization.DeltaModularIP.Shared.Flow
