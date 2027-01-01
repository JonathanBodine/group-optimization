import GeneralDeltaIP.Paper6.TableCycles

/-! # Counting visits in a lifted simple cycle

Positive occurrences at one table port are seen either as a tail at
the port or as a head at its mate. Equal head and tail counts convert
both to visits. For ordinary flows each cycle stays on a single sheet. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Tables

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

section
variable {E V : Type} (Y : GainMultidigraph (State V) E G)

def countAt (v x : State V) : ℤ := if x = v then 1 else 0

omit [AddCommGroup G] in
theorem endpoints {a z l} (b : State V → ℤ) (ok : Follows Y a l z) :
    b a + (l.map fun e ↦ b (Y.head e)).sum = b z + (l.map fun e ↦ b (Y.tail e)).sum := by
  induction l generalizing a with
  | nil =>
    obtain rfl : a = z := ok
    rfl
  | cons e l ih =>
    obtain ⟨rfl,h⟩ := ok
    specialize ih h
    simp only [List.map_cons,List.sum_cons]
    omega

omit [AddCommGroup G] in
theorem tail_visits (v : State V) (C : SimpleCycle Y) :
    (C.arcs.map fun e ↦ countAt v (Y.tail e)).sum = if v ∈ C.arcs.map Y.tail then 1 else 0 := by
  have eq : (C.arcs.map fun e ↦ countAt v (Y.tail e)).sum = ∑ x ∈ (C.arcs.map Y.tail).toFinset, countAt v x := by
    rw [List.sum_toFinset _ C.nodupVerts,List.map_map]
    rfl
  rw [eq]
  simp [countAt]

omit [AddCommGroup G] in
theorem compatible_sheet (dir : ∀ e, (Y.tail e).2 = (Y.head e).2)
    {a z l} (ok : Follows Y a l z) (v : State V) (hv : v ∈ l.map Y.tail) : v.2 = a.2 := by
  induction l generalizing a with
  | nil => simp at hv
  | cons e l ih =>
    obtain ⟨rfl,walk⟩ := ok
    rcases List.mem_cons.mp hv with rfl | h
    · rfl
    exact (ih walk h).trans (dir e).symm

omit [AddCommGroup G] in
theorem cycle_visits (v : State V) (cost : E → ℤ)
    (dom : ∀ e, cost e ≤ countAt v (Y.tail e) + countAt (mate v) (Y.head e))
    (C : SimpleCycle Y) :
    (C.arcs.map cost).sum ≤ 2 ∧
      ((∀ e, (Y.tail e).2 = (Y.head e).2) → (C.arcs.map cost).sum ≤ 1) := by
  have bound (l : List E) : (l.map cost).sum ≤ (l.map fun e ↦ countAt v (Y.tail e)).sum +
      (l.map fun e ↦ countAt (mate v) (Y.head e)).sum := by
    induction l with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons]
      linarith [dom e]
  have eq := endpoints Y (countAt (mate v)) C.follows
  rw [C.closed,add_right_inj] at eq
  have hi := bound C.arcs
  rw [eq,tail_visits,tail_visits] at hi
  constructor
  · split_ifs at hi <;> omega
  intro dir
  split_ifs at hi with a b
  · have p := compatible_sheet Y dir C.follows v a
    have q := compatible_sheet Y dir C.follows (mate v) b
    have bad := q.trans p.symm
    simp [mate] at bad
  all_goals omega

omit [AddCommGroup G] in
theorem total_visits (v : State V) (cost : E → ℤ)
    (dom : ∀ e, cost e ≤ countAt v (Y.tail e) + countAt (mate v) (Y.head e))
    (L : List (SimpleCycle Y)) :
    ((L.flatMap fun C ↦ C.arcs).map cost).sum ≤ 2 * (L.length : ℤ) ∧
      ((∀ e, (Y.tail e).2 = (Y.head e).2) →
        ((L.flatMap fun C ↦ C.arcs).map cost).sum ≤ (L.length : ℤ)) := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    obtain ⟨u,w⟩ := cycle_visits Y v cost dom C
    constructor
    · linarith [ih.1]
    intro h
    linarith [w h,ih.2 h]

end
end GroupOptimization.GeneralDeltaIP.Paper.S6.Tables
