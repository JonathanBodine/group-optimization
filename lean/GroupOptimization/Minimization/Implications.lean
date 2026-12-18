module

public import GroupOptimization.Minimization.Isolation

/-!
# Explicit ring families and closure tables

Paper I, Section 2 and Appendix D. The finite family is used in specifications.
The closure algorithm scans only the arc list and membership masks, taking n rounds.
The flag permits an empty family when the ground set itself is empty.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

/-- The explicit input can contain loops, repeated arcs and inconsistent requirements. -/
structure Presentation (V : Type*) where
  empty : Bool
  required : Finset V
  excluded : Finset V
  arcs : List (V × V)

/-- A base and a row per vertex. An impossible vertex has the base as its row. -/
structure Table (V : Type*) where
  base : Finset V
  row : V → Finset V

variable {V : Type*} [DecidableEq V] {X Y P Q : Finset V} {L : Finset (Finset V)}

/-- Each row is a member. A vertex in a member forces the entire corresponding row,
and such a vertex occurs in its own row. -/
structure Represents (L : Finset (Finset V)) (T : Table V) : Prop where
  base_mem : T.base ∈ L
  base_le : ∀ ⦃X⦄, X ∈ L → T.base ⊆ X
  row_mem : ∀ v, T.row v ∈ L
  row_le : ∀ ⦃X⦄, X ∈ L → ∀ ⦃v⦄, v ∈ X → v ∈ T.row v ∧ T.row v ⊆ X

namespace Presentation

variable (d : Presentation V)

/-- Directed implications, with membership of the tail forcing membership of the head. -/
def Closed (X : Finset V) : Prop :=
  ∀ a ∈ d.arcs, a.1 ∈ X → a.2 ∈ X

instance (X : Finset V) : Decidable (d.Closed X) := by unfold Closed; infer_instance

theorem closed_union (hx : d.Closed X) (hy : d.Closed Y) : d.Closed (X ∪ Y) := by
  intro a ha hv
  exact Finset.mem_union.mpr ((Finset.mem_union.mp hv).imp (hx a ha) (hy a ha))

theorem closed_inter (hx : d.Closed X) (hy : d.Closed Y) : d.Closed (X ∩ Y) := by
  intro a ha hv
  obtain ⟨hu, hw⟩ := Finset.mem_inter.mp hv
  exact Finset.mem_inter.mpr ⟨hx a ha hu, hy a ha hw⟩

section Family
variable [Fintype V]

/-- Specification of the input family. Enumerating this set is unnecessary. -/
def family : Finset (Finset V) :=
  Finset.univ.filter fun X ↦
    d.empty = false ∧ d.required ⊆ X ∧ Disjoint X d.excluded ∧ d.Closed X

@[simp]
theorem mem_family :
    X ∈ d.family ↔ d.empty = false ∧ d.required ⊆ X ∧ Disjoint X d.excluded ∧ d.Closed X := by
  simp [family]

theorem ring : UnionInterClosed d.family where
  union := by
    intro X Y hx hy
    simp only [mem_family] at *
    exact ⟨hx.1, hx.2.1.trans Finset.subset_union_left,
      Finset.disjoint_union_left.mpr ⟨hx.2.2.1, hy.2.2.1⟩,
      d.closed_union hx.2.2.2 hy.2.2.2⟩
  inter := by
    intro X Y hx hy
    simp only [mem_family] at *
    exact ⟨hx.1, Finset.subset_inter hx.2.1 hy.2.1,
      Disjoint.mono_left Finset.inter_subset_left hx.2.2.1,
      d.closed_inter hx.2.2.2 hy.2.2.2⟩

theorem mem_pinned :
    X ∈ pin d.family P Q ↔ d.empty = false ∧ d.required ∪ P ⊆ X ∧
      Disjoint X (d.excluded ∪ Q) ∧ d.Closed X := by
  simp only [mem_pin, mem_family, Finset.union_subset_iff, Finset.disjoint_union_right]
  tauto

end Family

/-- Add all currently forced heads in one scan. -/
def expand (X : Finset V) : Finset V :=
  X ∪ ((d.arcs.filter fun a ↦ decide (a.1 ∈ X)).map Prod.snd).toFinset

theorem mem_expand {v : V} :
    v ∈ d.expand X ↔ v ∈ X ∨ ∃ a ∈ d.arcs, a.1 ∈ X ∧ a.2 = v := by
  simp only [expand, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq, and_assoc]

theorem expand_le (hs : X ⊆ Y) (hy : d.Closed Y) : d.expand X ⊆ Y := by
  intro v hv
  rcases d.mem_expand.mp hv with hx | ⟨a, ha, hx, rfl⟩
  · exact hs hx
  · exact hy a ha (hs hx)

theorem le_expand (X : Finset V) : X ⊆ d.expand X := Finset.subset_union_left

/-- A bounded loop whose iteration count is independent of the requirements. -/
def grow (X : Finset V) : ℕ → Finset V
  | 0 => X
  | i + 1 => d.expand (grow X i)

theorem le_grow (X : Finset V) (i : ℕ) : X ⊆ d.grow X i := by
  induction i with
  | zero => exact Finset.Subset.refl _
  | succ i ih => exact ih.trans (d.le_expand _)

theorem grow_le (hs : X ⊆ Y) (hy : d.Closed Y) (i : ℕ) : d.grow X i ⊆ Y := by
  induction i with
  | zero => exact hs
  | succ i ih => exact d.expand_le ih hy

theorem grow_dichotomy (X : Finset V) (i : ℕ) :
    d.Closed (d.grow X i) ∨ X.card + i ≤ (d.grow X i).card := by
  induction i with
  | zero => simp [grow]
  | succ i ih =>
    rw [grow]
    by_cases h : d.Closed (d.grow X i)
    · have he := Finset.Subset.antisymm (d.expand_le (Finset.Subset.refl _) h) (d.le_expand _)
      rw [he]
      exact Or.inl h
    · have hlt : d.grow X i ⊂ d.expand (d.grow X i) := by
        refine ⟨d.le_expand _, fun hle ↦ h ?_⟩
        intro a ha hv
        exact hle (d.mem_expand.mpr (Or.inr ⟨a, ha, hv, rfl⟩))
      exact Or.inr (Nat.lt_of_le_of_lt (ih.resolve_left h) (Finset.card_lt_card hlt))

variable [Fintype V]

/-- Compute the least closed superset in n rounds. -/
def closure (X : Finset V) : Finset V := d.grow X (Fintype.card V)

theorem le_closure (X : Finset V) : X ⊆ d.closure X := d.le_grow ..

theorem closure_le (hs : X ⊆ Y) (hy : d.Closed Y) : d.closure X ⊆ Y := d.grow_le hs hy _

theorem closed_closure (X : Finset V) : d.Closed (d.closure X) := by
  rcases d.grow_dichotomy X (Fintype.card V) with hc | h
  · exact hc
  · have hcard : Fintype.card V ≤ (d.closure X).card :=
      (Nat.le_add_left _ _).trans h
    have he := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
    rw [he]
    exact fun _ _ _ ↦ Finset.mem_univ _

/-- With a feasible base, infeasible singletons can safely use the base as a dummy row. -/
def rows (P Q : Finset V) : Table V where
  base := d.closure (d.required ∪ P)
  row v :=
    let R := d.closure (insert v (d.required ∪ P))
    if Disjoint R (d.excluded ∪ Q) then R else d.closure (d.required ∪ P)

/-- Detect emptiness before making any value queries. -/
def build (P Q : Finset V) : Option (Table V) :=
  if d.empty = false ∧ Disjoint (d.closure (d.required ∪ P)) (d.excluded ∪ Q) then
    some (d.rows P Q)
  else none

theorem rows_represent (he : d.empty = false)
    (hd : Disjoint (d.closure (d.required ∪ P)) (d.excluded ∪ Q)) :
    Represents (pin d.family P Q) (d.rows P Q) := by
  have hb : d.closure (d.required ∪ P) ∈ pin d.family P Q :=
    d.mem_pinned.mpr ⟨he, d.le_closure _, hd, d.closed_closure _⟩
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro X hx
    obtain ⟨_, hs, _, hc⟩ := d.mem_pinned.mp hx
    exact d.closure_le hs hc
  · intro v
    dsimp only [rows]
    split
    next hd' =>
      exact d.mem_pinned.mpr ⟨he, (Finset.subset_insert ..).trans (d.le_closure _),
        hd', d.closed_closure _⟩
    next => exact hb
  · intro X hx v hv
    obtain ⟨_, hs, hd', hc⟩ := d.mem_pinned.mp hx
    have hsub := d.closure_le (Finset.insert_subset hv hs) hc
    dsimp only [rows]
    rw [ite_eq_left (hd'.mono_left hsub)]
    exact ⟨d.le_closure _ (Finset.mem_insert_self ..), hsub⟩

/-- Exact closure-table contract in both branches. -/
theorem build_correct (P Q : Finset V) :
    match d.build P Q with
    | none => pin d.family P Q = ∅
    | some T => Represents (pin d.family P Q) T := by
  unfold build
  split_ifs with h
  · exact d.rows_represent h.1 h.2
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro X hx
    obtain ⟨he, hs, hd, hc⟩ := d.mem_pinned.mp hx
    exact h ⟨he, hd.mono_left (d.closure_le hs hc)⟩

end Presentation

end GroupOptimization.GroupSFM
