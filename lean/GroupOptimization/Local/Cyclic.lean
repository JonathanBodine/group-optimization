module

public import GroupOptimization.Local.LabelTest

/-!
# Sharp bound for a direct sum of cyclic p-groups

Paper I, Proposition 4.1. The upper bound holds over any ground type.
The lower bound uses one less than the order of each cyclic factor many
copies of its standard generator. The coordinate count also handles
trivial factors and the empty indexing type.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Prime

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) (a : ι → ℕ)

/-- A finite product represents the finite direct sum in the manuscript. -/
abbrev Cyclic := ∀ i, ZMod (p ^ a i)

def unit (i : ι) : Cyclic p a := Pi.single i 1

omit [Fintype ι] in
theorem unit_order (i : ι) : p ^ a i • unit p a i = 0 := by
  ext j
  rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  by_cases h : j = i
  · subst j
    rw [ZMod.natCast_self, zero_mul]
  rw [unit, Pi.single_eq_of_ne h, mul_zero]

variable [Fact p.Prime]

theorem unit_spans (x : Cyclic p a) : ∃ b : ι → ℕ, (∑ i, b i • unit p a i) = x := by
  refine ⟨fun i ↦ (x i).val, ?_⟩
  ext j
  rw [Finset.sum_apply, sum_eq_single j, Pi.smul_apply, unit, Pi.single_eq_same,
    nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  · intro i _ hi
    rw [Pi.smul_apply, unit, Pi.single_eq_of_ne (Ne.symm hi), smul_zero]
  simp

/-- The ideal witnessing the precise degree bound. -/
def cyclicFiltration : Filtration p (Cyclic p a) (weight p a) :=
  generated a (unit p a) (unit_order p a) (unit_spans p a)

/-- Ground set for the lower bound. -/
abbrev Copies := Σ i, Fin (p ^ a i - 1)

omit [DecidableEq ι] [Fact p.Prime] in
theorem copies_card : Fintype.card (Copies p a) = weight p a := by
  simp [Copies, Fintype.card_sigma, weight]

def copiesLabel (x : Copies p a) : Cyclic p a := unit p a x.1

omit [Fintype ι] [Fact p.Prime] in
private theorem copies_fiber (X : Finset (Copies p a)) (i : ι) :
    (X.filter fun x ↦ x.1 = i).card ≤ p ^ a i - 1 := by
  let f (j : Fin (p ^ a i - 1)) : Copies p a := ⟨i, j⟩
  have h : X.filter (fun x ↦ x.1 = i) ⊆ univ.image f := by
    rintro ⟨k, j⟩ hx
    have hk : k = i := (mem_filter.mp hx).2
    subst k
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by simp))

omit [Fintype ι] [Fact p.Prime] in
private theorem copies_projection (X : Finset (Copies p a)) (i : ι) :
    (∑ x ∈ X, copiesLabel p a x) i = (X.filter fun x ↦ x.1 = i).card := by
  rw [Finset.sum_apply]
  trans ∑ x ∈ X, if x.1 = i then (1 : ZMod (p ^ a i)) else 0
  · apply sum_congr rfl
    rintro ⟨k, j⟩ _
    change Pi.single (M := fun i ↦ ZMod (p ^ a i)) k 1 i = if k = i then 1 else 0
    by_cases h : k = i
    · subst k
      simp
    rw [Pi.single_eq_of_ne (Ne.symm h), ite_eq_right h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

omit [Fintype ι] in
/-- No nonempty subset of the copies has label zero. -/
theorem copies_nonzero {X : Finset (Copies p a)} (h : X.Nonempty) :
    (∑ x ∈ X, copiesLabel p a x) ≠ 0 := by
  obtain ⟨x, hx⟩ := h
  have hp : 0 < (X.filter fun y ↦ y.1 = x.1).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hlt := (copies_fiber p a X x.1).trans_lt
    (Nat.sub_lt (pow_pos (Fact.out : p.Prime).pos _) (by decide))
  intro he
  have hh := copies_projection p a X x.1
  rw [he, Pi.zero_apply] at hh
  have h0 := congrArg ZMod.val hh
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt hlt] at h0
  exact hp.ne h0

theorem card_supermodular {V : Type*} [DecidableEq V] (D : Finset (Finset V)) :
    RewardSupermodular D (fun X ↦ (X.card : ℝ)) := by
  intro X Y _ _
  change (X.card : ℝ) + Y.card ≤ ((X ∩ Y).card : ℝ) + (X ∪ Y).card
  rw [add_comm ((X ∩ Y).card : ℝ), ← Nat.cast_add, ← Nat.cast_add, card_union_add_card_inter]

theorem meet_singletons {V : Type*} [DecidableEq V] [Fintype V] {P : Finset V}
    (h : ∀ v, (({v} : Finset V) ∩ P).Nonempty) : Fintype.card V ≤ P.card := by
  rw [← card_univ]
  apply card_le_card
  intro v _
  obtain ⟨w, hw⟩ := h v
  obtain ⟨hv, hp⟩ := mem_inter.mp hw
  exact mem_singleton.mp hv ▸ hp

/-- Lower bound in Proposition 4.1. Every singleton must be met. -/
theorem copies_lower {d : ℕ} (h : RewardBound (Copies p a) (Cyclic p a) d) :
    weight p a ≤ d := by
  have hr : UnionInterClosed (univ : Finset (Finset (Copies p a))) :=
    ⟨fun _ _ _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩
  have hz (X : Finset (Copies p a)) (_ : X ∈ univ)
      (he : (∑ x ∈ X, copiesLabel p a x) = 0) : (X.card : ℝ) ≤ 0 := by
    by_cases hx : X = ∅
    · simp [hx]
    exact False.elim (copies_nonzero p a (nonempty_iff_ne_empty.mpr hx) he)
  obtain ⟨P, hp, hh⟩ := h univ _ _ hr (mem_univ _) (card_supermodular _) (by simp) hz
  rw [← copies_card]
  exact (meet_singletons (P := P) fun v ↦ hh _ (mem_univ _) (by simp)).trans hp

end GroupOptimization.Positive.Local.Prime
