module

public import GroupOptimization.Minimization.Interior
import Mathlib.Tactic.Linarith

/-!
# A submodular extension from an explicit ring family to the whole cube

Paper I, Appendix D. This proof uses a common modular penalty. Computing the penalty
requires two queries at the extremes and two per vertex. Only members of the *pinned*
family are queried. The same samples give a bound on the magnitude of every value
of the extension. This last observation permits the integer SchrijverSFM budget to depend
on values actually obtained even if the original oracle has no advertised size bound.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

open GroupOptimization.Positive

variable {V C : Type*} [DecidableEq V] [Fintype V]
variable {X Y : Finset V} {L : Finset (Finset V)} {T : Table V} {vs : List V}

/-- Each row is paired with its largest feasible remainder after deleting its vertex.
For a compulsory vertex this is just the base again. -/
def Table.samples (T : Table V) (vs : List V) : List (Finset V) :=
  T.base :: T.inside Finset.univ ::
    (vs.map T.row ++ vs.map fun v ↦ T.inside ((T.row v).erase v))

theorem Represents.samples_mem (ht : Represents L T) (hL : UnionInterClosed L)
    (hx : X ∈ T.samples vs) : X ∈ L := by
  simp only [Table.samples, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
  · exact ht.base_mem
  · exact ht.inside_mem hL _
  · exact ht.row_mem _
  · exact ht.inside_mem hL _

variable [CommRing C] [LinearOrder C] [IsStrictOrderedRing C] {f : Finset V → C} {b : C}

/-- A scan over a finite list of values. No auxiliary rational denominator is needed. -/
def envelope : List C → C
  | [] => 0
  | x :: xs => max |x| (envelope xs)

theorem envelope_nonneg (xs : List C) : 0 ≤ envelope xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => exact (abs_nonneg x).trans (le_max_left ..)

omit [IsStrictOrderedRing C] in
theorem le_envelope {x : C} {xs : List C} (hx : x ∈ xs) : |x| ≤ envelope xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact le_max_left ..
    · exact (ih hy).trans (le_max_right ..)

/-- Maximum magnitude of the responses at the fixed sample masks. -/
def Table.price (T : Table V) (vs : List V) (f : Finset V → C) : C :=
  envelope ((T.samples vs).map f)

/-- The condition on a penalty computed from the sample queries. -/
structure Priced (T : Table V) (f : Finset V → C) (b : C) : Prop where
  nonneg : 0 ≤ b
  base : |f T.base| ≤ b
  top : |f (T.inside Finset.univ)| ≤ b
  row : ∀ v, |f (T.row v)| ≤ b
  lower : ∀ v, |f (T.inside ((T.row v).erase v))| ≤ b

theorem Table.priced (T : Table V) (all : ∀ v, v ∈ vs) (f : Finset V → C) :
    Priced T f (T.price vs f) := by
  have aux (X : Finset V) (hx : X ∈ T.samples vs) : |f X| ≤ T.price vs f :=
    le_envelope (List.mem_map_of_mem hx)
  refine ⟨envelope_nonneg _, aux _ (by simp [samples]),
    aux _ (by simp [samples]), fun v ↦ aux _ ?_, fun v ↦ aux _ ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map_of_mem (all v))))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (all v))))

/-- Subtract a modular function so that the result is order reversing on the family. -/
def shifted (f : Finset V → C) (b : C) (X : Finset V) : C := f X - 2 * b * X.card

omit [Fintype V] in
private theorem card_modular (X Y : Finset V) :
    ((X ∩ Y).card : C) + (X ∪ Y).card = (X.card : C) + Y.card := by
  rw [add_comm]
  exact_mod_cast Finset.card_union_add_card_inter X Y

omit [Fintype V] in
theorem SubmodularOn.shift (hf : SubmodularOn L f) (b : C) :
    SubmodularOn L (shifted f b) := by
  intro X Y hx hy
  unfold shifted
  linarith only [hf hx hy, congrArg (2 * b * ·) (card_modular (C := C) X Y)]

/-- The increment from adding a minimum-cardinality new row is at most twice the
largest sampled magnitude. Chaining these comparisons proves antitonicity. -/
theorem Priced.antitone (hb : Priced T f b) (ht : Represents L T) (hL : UnionInterClosed L)
    (hf : SubmodularOn L f) (hx : X ∈ L) (hy : Y ∈ L) (h : X ⊆ Y) :
    shifted f b Y ≤ shifted f b X := by
  suffices aux : ∀ k : ℕ, ∀ A ∈ L, A ⊆ Y → Y.card ≤ A.card + k →
      shifted f b Y ≤ shifted f b A from aux Y.card X hx h (by omega)
  intro k
  induction k with
  | zero =>
    intro A _ ha hc
    rw [Finset.eq_of_subset_of_card_le ha (by omega)]
  | succ k ih =>
    intro A ha hsub hc
    by_cases he : Y ⊆ A
    · rw [Finset.Subset.antisymm he hsub]
    obtain ⟨v, hv, hlt, hint⟩ := ht.row_step hL ha hy ⟨hsub, he⟩
    have hcard := Finset.card_lt_card hlt
    refine (ih _ (hL.union ha (ht.row_mem v)) (Finset.union_subset hsub hv) (by omega)).trans ?_
    have hcost := hf ha (ht.row_mem v)
    rw [hint] at hcost
    have hcard' : (A.card : C) + 1 ≤ (A ∪ T.row v).card := by
      exact_mod_cast Nat.succ_le_of_lt hcard
    have hcost' := mul_le_mul_of_nonneg_left hcard' (mul_nonneg (show (0:C) ≤ 2 by norm_num)
      hb.nonneg)
    unfold shifted
    linarith only [hcost, (abs_le.mp (hb.row v)).2, (abs_le.mp (hb.lower v)).1, hcost']

/-- The Boolean extension needs one further query, at the interior of the supplied mask. -/
def Table.extend (T : Table V) (f : Finset V → C) (b : C) (X : Finset V) : C :=
  shifted f b (T.inside X) + 2 * b * (X ∪ T.base).card

omit [LinearOrder C] [IsStrictOrderedRing C] in
theorem Represents.extend_eq (ht : Represents L T) (hx : X ∈ L) (f : Finset V → C) (b : C) :
    T.extend f b X = f X := by
  rw [Table.extend, ht.inside_eq hx, Finset.union_eq_left.mpr (ht.base_le hx), shifted,
    sub_add_cancel]

theorem Priced.inside_le (hb : Priced T f b) (X : Finset V) :
    f (T.inside X) ≤ T.extend f b X := by
  have hcard : ((T.inside X).card : C) ≤ (X ∪ T.base).card := by
    exact_mod_cast Finset.card_le_card (T.inside_le X)
  unfold Table.extend shifted
  linarith only [mul_le_mul_of_nonneg_left hcard (mul_nonneg (show (0 : C) ≤ 2 by norm_num)
    hb.nonneg)]

/-- A full-cube minimizer projects to an ordinary minimizer in the original ring family. -/
theorem Priced.minimizes (hb : Priced T f b) (ht : Represents L T) (hL : UnionInterClosed L)
    (hx : ∀ Y, T.extend f b X ≤ T.extend f b Y) : AttainsMinimum L f (T.inside X) :=
  ⟨ht.inside_mem hL X, fun Y hy ↦ (hb.inside_le X).trans ((hx Y).trans_eq (ht.extend_eq hy f b))⟩

/-- Full-cube submodularity, with no hypotheses on values outside the ring family. -/
theorem Priced.submodular (hb : Priced T f b) (ht : Represents L T) (hL : UnionInterClosed L)
    (hf : SubmodularOn L f) (X Y : Finset V) :
    T.extend f b (X ∩ Y) + T.extend f b (X ∪ Y) ≤ T.extend f b X + T.extend f b Y := by
  have hi := ht.inside_mem hL
  have hle := hb.antitone ht hL hf (hL.union (hi X) (hi Y)) (hi _) (T.inside_union X Y)
  have hsub := hf.shift b (hi X) (hi Y)
  have mod := card_modular (C := C) (X ∪ T.base) (Y ∪ T.base)
  unfold Table.extend
  rw [ht.inside_inter hL, Finset.inter_union_distrib_right, Finset.union_union_distrib_right]
  linarith only [hle, hsub, congrArg (2 * b * ·) mod]

end GroupOptimization.GroupSFM
