module

public import GroupOptimization.Local.Optimum

/-!
# Reverting positive penalties

At an optimum a nonempty set of positive-penalty choices can never be reverted
without changing the total label. Their changes therefore yield at least k+1
forbidden labels for the remaining tables, paying for all pattern pins.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] {d : ℕ}
variable {L : Finset (Finset V)} {f F : Finset V → ℝ} {M : Menu V G ι d}
variable {S X : Finset V} {I J B : Finset ι} {r : G} {a : ι → G} {p : ι → ℝ}

/-- Redesignate the chosen zero-price option as default on the pattern of S.
This leaves all costs and all feasible tuples unchanged. -/
def reset (M : Menu V G ι d) (S : Finset V) (a : ι → G) (p : ι → ℝ) : Menu V G ι d :=
  { M with
    defaultLabel := fun j X ↦ if p j = 0 ∧ M.Same j X S then a j else M.defaultLabel j X }

theorem Valid.reset (h : M.Valid L J F) (hs : S ∈ L) (ha : M.Choices J S a p) :
    (M.reset S a p).Valid L J F := by
  refine ⟨h.modular, h.ordered, ?_, h.nonneg, ?_, h.uncross⟩
  · intro j hj X Y hx hy he
    obtain ⟨hd, ho⟩ := h.depends j hj hx hy he
    have heq : M.Same j X S ↔ M.Same j Y S := ⟨he.symm.trans, he.trans⟩
    exact ⟨by simp only [Menu.reset, hd, heq], ho⟩
  intro j hj X hx
  change M.offer j X _ _
  by_cases he : p j = 0 ∧ M.Same j X S
  · simp only [Menu.reset, he]
    rw [(h.depends j hj hx hs he.2).2]
    simpa [he.1] using ha j hj
  simpa [Menu.reset, he] using h.defaults j hj hx

/-- The indices of strictly positive penalties. -/
def paid (J : Finset ι) (p : ι → ℝ) : Finset ι := J.filter fun j ↦ 0 < p j

omit [DecidableEq V] [AddCommGroup G] in
@[simp] theorem mem_paid {j : ι} : j ∈ paid J p ↔ j ∈ J ∧ 0 < p j := mem_filter

/-- Revert any chosen active subset to the table defaults at zero price. -/
theorem Valid.revert (h : M.Valid L J F) (hs : S ∈ L) (ha : M.Choices J S a p)
    (B : Finset ι) :
    M.Choices J S (switch a (fun j ↦ M.defaultLabel j S) B) (switch p (fun _ ↦ 0) B) := by
  intro j hj
  by_cases hb : j ∈ B
  · simpa [switch, hb] using h.defaults _ hj hs
  simpa [switch, hb] using ha j hj

omit [DecidableEq V] [AddCommGroup G] in
theorem reverted_sum (p : ι → ℝ) (hb : B ⊆ J) :
    ∑ j ∈ J, switch p (fun _ ↦ 0) B j = (∑ j ∈ J, p j) - ∑ j ∈ B, p j := by
  simp [sum_switch hb, sum_neg_distrib, sub_eq_add_neg]

/-- With the new defaults, the paid choices form a switchable block. -/
theorem Minimum.fixed (ho : M.Minimum L J f r S a p) (h : M.Valid L J F) :
    (M.reset S a p).Fixed J (paid J p) S r a (fun j ↦ M.defaultLabel j S) (∑ j ∈ J, p j) := by
  have hi : paid J p ⊆ J := filter_subset _ _
  refine ⟨hi, ho.label, ?_, ?_⟩
  · intro j hj hn
    have hp : p j = 0 := le_antisymm (le_of_not_gt fun h ↦ hn (mem_paid.mpr ⟨hj, h⟩))
      (h.nonneg j hj ho.member (ho.choices j hj))
    have he : M.Same j S S := fun _ ↦ rfl
    simp [Menu.reset, hp, he]
  intro B hb
  let q := switch p (fun _ ↦ 0) B
  have hc := h.revert ho.member ho.choices B
  refine ⟨q, fun j hj ↦ hc j (hi hj), ?_⟩
  have hle : ∑ j ∈ paid J p, q j ≤ ∑ j ∈ J, q j :=
    sum_le_sum_of_subset_of_nonneg hi (fun j hj _ ↦ h.nonneg j hj ho.member (hc j hj))
  refine hle.trans ?_
  unfold q
  rw [reverted_sum p (hb.trans hi)]
  exact sub_le_self _ (sum_nonneg fun j hj ↦ (mem_paid.mp (hb hj)).2.le)

/-- No nonempty reversion of paid choices preserves the total label. -/
theorem Minimum.no_reversion (ho : M.Minimum L J f r S a p) (h : M.Valid L J F)
    (hb : B ⊆ paid J p) (hn : B.Nonempty) :
    r + ∑ j ∈ B, (M.defaultLabel j S - a j) ∉ ({r} : Finset G) := by
  intro he
  have hs : B ⊆ J := hb.trans (filter_subset _ _)
  have hlabel : M.value J S (switch a (fun j ↦ M.defaultLabel j S) B) = r := by
    unfold value
    rw [sum_switch hs, ← add_assoc]
    have hr := ho.label
    unfold value at hr
    rw [hr]
    exact mem_singleton.mp he
  have hle := ho.best S ho.member _ _ (h.revert ho.member ho.choices B) hlabel
  rw [reverted_sum p hs] at hle
  have hpos : 0 < ∑ j ∈ B, p j := sum_pos (fun _ hj ↦ (mem_paid.mp (hb hj)).2) hn
  linarith

/-- The enlarged forbidden set contains at least k+1 elements. -/
theorem Minimum.paid_card [Fintype G] (ho : M.Minimum L J f r S a p) (h : M.Valid L J F) :
    1 + (paid J p).card ≤
      (enlarged {r} r (fun j ↦ M.defaultLabel j S - a j) (paid J p)).card := by
  simpa only [card_singleton] using
    card_enlarged (mem_singleton_self r) (δ := fun j ↦ M.defaultLabel j S - a j)
      (I := paid J p) (fun _ ↦ ho.no_reversion h)

end GroupOptimization.Positive.Local.Menu
