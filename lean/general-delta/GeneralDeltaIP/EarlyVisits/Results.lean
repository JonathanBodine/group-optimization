import GeneralDeltaChallenges.Obstruction

/-! # Finding an eligible earlier visit in two lists

In each list the last block to receive its first visit among the
exceptional blocks must exclude all the other exceptional blocks.
Hence at most m + 1 blocks can fail for either list.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

namespace Visit

variable {U : Type} {t : ℕ} (W : Fin t → Set U)

def Earlier (L : List U) (i j : Fin t) : Prop :=
  ∃ P x Q, L = P ++ x :: Q ∧ x ∈ W j ∧ ∀ z ∈ P ++ [x], z ∉ W i

theorem latest (dis : Pairwise fun i j ↦ Disjoint (W i) (W j)) (L : List U)
    (B : Finset (Fin t)) (ne : B.Nonempty) (hit : ∀ i ∈ B, ∃ x ∈ L, x ∈ W i) :
    ∃ i ∈ B, ∀ j ∈ B, j ≠ i → Earlier W L i j := by
  induction L generalizing B with
  | nil =>
    obtain ⟨i, hi⟩ := ne
    simpa using hit i hi
  | cons v L ih =>
    let C := B.filter (fun i ↦ v ∉ W i)
    by_cases some : C.Nonempty
    · have rest (i) (hi : i ∈ C) : ∃ x ∈ L, x ∈ W i := by
        obtain ⟨mem, miss⟩ := mem_filter.mp hi
        obtain ⟨x, hx, hx'⟩ := hit i mem
        exact ⟨x, (List.mem_cons.mp hx).resolve_left (fun e ↦ miss (e ▸ hx')), hx'⟩
      obtain ⟨i, hi, last⟩ := ih C some rest
      obtain ⟨mem, miss⟩ := mem_filter.mp hi
      refine ⟨i, mem, fun j hj diff ↦ ?_⟩
      by_cases atHead : v ∈ W j
      · exact ⟨[], v, L, rfl, atHead, by simpa using miss⟩
      obtain ⟨P, x, Q, eq, found, skip⟩ := last j (mem_filter.mpr ⟨hj, atHead⟩) diff
      refine ⟨v :: P, x, Q, by rw [eq]; rfl, found, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact miss
      exact skip z hz
    have all (i) (hi : i ∈ B) : v ∈ W i := by
      by_contra h
      exact some ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    obtain ⟨i, hi⟩ := ne
    exact ⟨i, hi, fun j hj diff ↦ (Set.disjoint_left.mp (dis diff) (all j hj) (all i hi)).elim⟩

def Good (E : Fin t → Finset (Fin t)) (L : List U) (i : Fin t) : Prop :=
  (∀ x ∈ L, x ∉ W i) ∨ ∃ j ∉ E i, Earlier W L i j

theorem bound {m : ℕ} (dis : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (E : Fin t → Finset (Fin t)) (cost : ∀ i, (E i).card ≤ m) (L : List U) :
    (univ.filter (fun i ↦ ¬ Good W E L i)).card ≤ m+1 := by
  let B := univ.filter (fun i ↦ ¬ Good W E L i)
  rcases B.eq_empty_or_nonempty with empty | ne
  · change B.card ≤ _
    simp [empty]
  have hit (i) (hi : i ∈ B) : ∃ x ∈ L, x ∈ W i := by
    by_contra! miss
    exact (mem_filter.mp hi).2 (Or.inl miss)
  obtain ⟨i, hi, last⟩ := latest W dis L B ne hit
  have sub : B ⊆ insert i (E i) := by
    intro j hj
    by_cases eq : j = i
    · exact mem_insert.mpr (Or.inl eq)
    refine mem_insert.mpr (Or.inr ?_)
    by_contra ok
    exact (mem_filter.mp hi).2 (Or.inr ⟨j, ok, last j hj eq⟩)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (cost i) 1))

end Visit

theorem earlyVisits {U : Type} {t m : ℕ} (W : Fin t → Set U)
    (dis : Pairwise fun i j ↦ Disjoint (W i) (W j)) (E : Fin t → Finset (Fin t))
    (cost : ∀ i, (E i).card ≤ m) (large : 2*(m+1) < t) (L : Bool → List U) :
    ∃ i, ∀ d, (∀ x ∈ L d, x ∉ W i) ∨
      ∃ j ∉ E i, ∃ P x Q, L d = P ++ x :: Q ∧ x ∈ W j ∧ ∀ z ∈ P ++ [x], z ∉ W i := by
  let B (d : Bool) := univ.filter (fun i ↦ ¬ Visit.Good W E (L d) i)
  have size (d) : (B d).card ≤ m+1 := Visit.bound W dis E cost (L d)
  have lt : (B false ∪ B true).card < (univ : Finset (Fin t)).card := by
    rw [card_univ, Fintype.card_fin]
    refine (card_union_le _ _).trans_lt ?_
    have := size false
    have := size true
    omega
  obtain ⟨i, _, free⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [B, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at free
  exact ⟨i, fun d ↦ by cases d; exact free.1; exact free.2⟩

end GroupOptimization.GeneralDeltaIP.Flow
