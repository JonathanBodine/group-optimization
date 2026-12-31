import GeneralDeltaChallenges.ProfileCones
import GeneralDeltaIP.ProfileBasis.Results
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V I : Type} [DecidableEq V] [DecidableEq I]
  {L R : Finset (Finset V)} {F : Finset V → ℚ} {M : ℚ}
  {B : Finset V} {u : I → V}

private def cut (B : Finset V) (g : I → Finset V) (A : Finset I) :=
  B.filter fun x ↦ ∀ i ∈ A, x ∈ g i

omit [DecidableEq I] in
private theorem cut_mem {x : V} {g : I → Finset V} {A : Finset I} :
    x ∈ cut B g A ↔ x ∈ B ∧ ∀ i ∈ A, x ∈ g i := mem_filter

omit [DecidableEq V] in
private theorem cone_mem {r : V → V → Prop} {x y : V} :
    x ∈ cone r B y ↔ x ∈ B ∧ r x y := by simp only [cone, mem_filter]

omit [DecidableEq V] in
private theorem cell_mem {r : V → V → Prop} {x y : V} :
    x ∈ cell r B y ↔ x ∈ B ∧ r x y ∧ r y x := by simp only [cell, mem_filter]

private theorem price (h : Reward L F) (cap : ∀ X ∈ L, F X ≤ M)
    (base : B ∈ L) (g : I → Finset V) (ok : ∀ i, g i ∈ L ∧ 0 ≤ F (g i))
    (A : Finset I) :
    cut B g A ∈ L ∧ F B - A.card * M ≤ F (cut B g A) := by
  induction A using Finset.induction_on with
  | empty => simp [cut, base]
  | @insert i A hi ih =>
    have eq : cut B g (insert i A) = cut B g A ∩ g i := by
      ext x
      simp [cut, and_left_comm, and_comm]
    rw [eq, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    obtain ⟨mem, nonneg⟩ := ok i
    refine ⟨h.inter ih.1 mem, ?_⟩
    linarith only [ih.2, h.sup ih.1 mem, cap _ (h.union ih.1 mem), nonneg]

private theorem pair_price (h : Reward L F) (v w : V) :
    let Y := outside (rows L F) v ∪ outside (rows L F) w
    Y ∈ L ∧ 0 ≤ F Y := by
  let T := (rows L F).filter (v ∉ ·)
  let U := (rows L F).filter (w ∉ ·)
  have eq : sky (T ∪ U) = sky T ∪ sky U := by
    ext x
    simp [or_and_right, exists_or]
  have bound := (h.row_union (show T ∪ U ⊆ rows L F from
    union_subset (filter_subset _ _) (filter_subset _ _))).2
  rw [eq] at bound
  exact bound

variable [Fintype I]

/-- Retain exactly the points of the anchor below at most one selected profile. -/
private def core (R : Finset (Finset V)) (B : Finset V) (u : I → V) :=
  cut B (fun p : I × I ↦ outside R (u p.1) ∪ outside R (u p.2))
    (univ.filter fun p ↦ p.1 ≠ p.2)

private theorem core_mem {x : V} :
    x ∈ core R B u ↔ x ∈ B ∧ ∀ i j, higher R x (u i) → higher R x (u j) → i = j := by
  constructor
  · intro hx
    obtain ⟨xb, ok⟩ := cut_mem.mp hx
    refine ⟨xb, fun i j hi hj ↦ ?_⟩
    by_contra ne
    have meet := ok (i,j) (mem_filter.mpr ⟨mem_univ _, ne⟩)
    exact (mem_union.mp meet).elim (fun h ↦ mem_outside.mp h hi) (fun h ↦ mem_outside.mp h hj)
  rintro ⟨xb, ok⟩
  refine cut_mem.mpr ⟨xb, ?_⟩
  intro p hp
  rw [mem_union, mem_outside, mem_outside]
  exact or_iff_not_imp_left.mpr fun hi hj ↦
    (mem_filter.mp hp).2 (ok _ _ (not_not.mp hi) hj)

private theorem core_price (h : Reward L F) (pos : 0 ≤ M) (cap : ∀ X ∈ L, F X ≤ M)
    (base : B ∈ L) (u : I → V) :
    let T := core (rows L F) B u
    T ∈ L ∧ F B - (Fintype.card I : ℚ)^2 * M ≤ F T := by
  let A := (univ : Finset (I × I)).filter fun p ↦ p.1 ≠ p.2
  have bd : (A.card : ℚ) ≤ (Fintype.card I : ℚ)^2 := by
    have card := card_le_univ A
    rw [Fintype.card_prod, ← pow_two] at card
    exact_mod_cast card
  obtain ⟨mem, score⟩ := price h cap base
    (fun p : I × I ↦ outside (rows L F) (u p.1) ∪ outside (rows L F) (u p.2))
    (fun p ↦ pair_price h _ _) A
  exact ⟨mem, (sub_le_sub_left (mul_le_mul_of_nonneg_right bd pos) _).trans score⟩

private def slots (R : Finset (Finset V)) (B : Finset V) (u : I → V) (i : I) :=
  cone (higher R) (core R B u) (u i)

private theorem slot_mem {x : V} {i : I} :
    x ∈ slots R B u i ↔ x ∈ core R B u ∧ higher R x (u i) := by
  exact cone_mem

private theorem cut_eq (v : I → V) (below : ∀ i, higher R (v i) (u i)) (A : Finset I) :
    B \ ((B \ core R B u) ∪ A.biUnion (fun i ↦ cone (higher R) (slots R B u i) (v i))) =
      cut (core R B u) (fun i ↦ outside R (v i)) A := by
  ext x
  constructor
  · intro hx
    obtain ⟨xb, avoid⟩ := mem_sdiff.mp hx
    have xc : x ∈ core R B u := by
      by_contra hn
      exact avoid (mem_union_left _ (mem_sdiff.mpr ⟨xb, hn⟩))
    refine cut_mem.mpr ⟨xc, fun i hi ↦ mem_outside.mpr fun step ↦ ?_⟩
    exact avoid (mem_union_right _ (mem_biUnion.mpr ⟨i, hi,
      cone_mem.mpr ⟨slot_mem.mpr ⟨xc, step.trans (below i)⟩, step⟩⟩))
  intro hx
  obtain ⟨xc, avoid⟩ := cut_mem.mp hx
  refine mem_sdiff.mpr ⟨(core_mem.mp xc).1, ?_⟩
  intro removed
  rcases mem_union.mp removed with bad | bad
  · exact (mem_sdiff.mp bad).2 xc
  obtain ⟨i, hi, down⟩ := mem_biUnion.mp bad
  exact mem_outside.mp (avoid i hi) (cone_mem.mp down).2

theorem profileCones : ProfileCones := by
  intro V I _ _ _ L F M B u h pos cap up mem inc
  let R := rows L F
  refine ⟨B \ core R B u, slots R B u, sdiff_subset, ?_, ?_, ?_⟩
  · intro i _ j _ ne
    refine disjoint_left.mpr fun x xi xj ↦ ?_
    obtain ⟨xc, hi⟩ := slot_mem.mp xi
    exact ne ((core_mem.mp xc).2 i j hi (slot_mem.mp xj).2)
  · intro i
    have contained : profile R (u i) ⊆ slots R B u i := by
      intro x hx
      obtain ⟨_, ix, xi⟩ := mem_profile.mp hx
      exact slot_mem.mpr ⟨core_mem.mpr ⟨up.2 _ (mem i) _ ix,
        fun j k xj xk ↦ (inc i j (ix.trans xj)).symm.trans (inc i k (ix.trans xk))⟩, xi⟩
    refine ⟨contained (self_mem_profile (up.1 (mem i))),
      fun x hx ↦ (core_mem.mp (slot_mem.mp hx).1).1,
      disjoint_left.mpr (fun _ ho hd ↦ (mem_sdiff.mp ho).2 (slot_mem.mp hd).1), ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨xd, xi, ix⟩ := cell_mem.mp hx
      exact mem_profile.mpr ⟨up.1 (core_mem.mp (slot_mem.mp xd).1).1, ix, xi⟩
    intro hx
    exact cell_mem.mpr ⟨contained hx, (mem_profile.mp hx).2.2, (mem_profile.mp hx).2.1⟩
  intro v hv A
  dsimp only
  rw [cut_eq v (fun i ↦ (hv i).2) A]
  obtain ⟨base, first⟩ := core_price h pos cap (h.up_mem up) u
  obtain ⟨ok, second⟩ := price h cap base (fun i ↦ outside R (v i))
    (fun i ↦ (h.outside (v i)).2) A
  have bd : (A.card : ℚ) ≤ (Fintype.card I : ℚ) := Nat.cast_le.mpr (card_le_univ A)
  refine ⟨ok, ?_⟩
  unfold R at second
  linarith only [first, second, mul_le_mul_of_nonneg_right bd pos]

end GroupOptimization.GeneralDeltaIP.PolyHit
