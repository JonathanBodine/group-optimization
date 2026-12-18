import GroupOptimization.Tape.Output
import GroupOptimization.Statements.LaminarTrees

/-!
# Every field emitted by LaminarTrees is integral

These lemmas cover the entire serialized object, including all signs,
the graph and signed-matrix payloads, ordered link keys, and the
per-bag supplementary records. Decoding only the signed numerator is
therefore exact.
-/

namespace GroupOptimization.GroupSFM.Machine.Tape

open Polyhedra StarRefinement LaminarTrees

private def Whole (xs : List ℚ) := ∀ q ∈ xs, q.den = 1

private theorem join {xs ys : List ℚ} :
    Whole (xs ++ ys) ↔ Whole xs ∧ Whole ys := by
  simp [Whole, or_imp, forall_and]

private theorem prepend {q : ℚ} {xs : List ℚ} :
    Whole (q :: xs) ↔ q.den = 1 ∧ Whole xs := by
  simp [Whole]

private theorem empty : Whole [] := by simp [Whole]

private theorem flatten {xs : List (List ℚ)} (h : ∀ y ∈ xs, Whole y) : Whole xs.flatten := by
  intro q hq
  obtain ⟨y, hy, hq⟩ := List.mem_flatten.mp hq
  exact h y hy q hq

private theorem flat {α : Type*} {xs : List α} {f : α → List ℚ}
    (h : ∀ a, Whole (f a)) : Whole (xs.flatMap f) := by
  intro q hq
  obtain ⟨a, _, hq⟩ := List.mem_flatMap.mp hq
  exact h a q hq

private theorem array {k : ℕ} {f : Fin k → ℚ} (h : ∀ i, (f i).den = 1) :
    Whole (List.ofFn f) := by
  intro q hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  exact h i

private theorem ids {k m : ℕ} (a : Fin k → Fin m) : Whole (IntegerTape.idArray a) :=
  array fun _ ↦ Rat.den_natCast _

private theorem rows {k m : ℕ} (A : Mat ℤ k m) : Whole (RationalSolve.rowMajor (A.map Int.cast)) := by
  apply flatten
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact array fun _ ↦ Rat.den_intCast _

private theorem signs {m : ℕ} (f : Fin m → Bool) :
    Whole (List.ofFn fun i ↦ if f i then (1 : ℚ) else 0) := by
  apply array
  intro i
  split <;> simp

private theorem bag (b : Bag) : Whole b.encode := by
  rcases b with ⟨i, m, d, lab, neg⟩
  cases d <;> simp [Bag.encode, join, prepend, ids, signs, rows,
    show Whole (List.ofFn fun j ↦ (lab j : ℚ)) from array fun _ ↦ Rat.den_natCast _]

private theorem link (l : Link) : Whole l.encode := by
  have h : Whole (l.keys.map Nat.cast) := by
    intro q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    exact Rat.den_natCast _
  simp [Link.encode, prepend, h]

private theorem extra {m : ℕ} (d : Display m) (s : Supplement d) : Whole (encodeExtra d s) := by
  cases d <;> simp [encodeExtra, TreePaths.entries, prepend, rows]
  exact ids s

theorem output_whole (o : Output) (n : ℕ) :
    ∀ q ∈ (o.encode n).2, q.den = 1 := by
  change Whole (o.encode n).2
  refine join.mpr ⟨?_, flatten ?_⟩
  · unfold SumTree.encode
    exact join.mpr ⟨join.mpr ⟨by simp [prepend, empty], flat bag⟩, flat link⟩
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact extra _ _

theorem decode_output (o : Output) (n : ℕ) :
    (integers (TreePaths.outputBits (o.encode n))).map Int.cast = (o.encode n).2 := by
  rw [integers_output, List.map_map]
  exact List.map_congr_left (g := id) (fun q hq ↦
    (Rat.den_eq_one_iff q).mp (output_whole o n q hq)) |>.trans (List.map_id _)

end GroupOptimization.GroupSFM.Machine.Tape
