module

public import GroupOptimization.Local.Sumsets
public import GroupOptimization.Local.Pins

/-!
# Affordable options and reserved tables

At budget α per table, affordable changes from the defaults form a sumset.
A small core of tables realizes the entire sumset. If a marked table has two
different affordable labels, we may require that table in the core.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] {d : ℕ}
variable {D : Finset (Finset V)} {F : Finset V → ℝ} {M : Menu V G ι d}
variable {X Y : Finset V} {I J W : Finset ι} {j : ι} {α : ℝ}

/-- Affordability is a per-table condition. -/
def Cheap (M : Menu V G ι d) (j : ι) (X : Finset V) (α : ℝ) (a : G) : Prop :=
  ∃ p, M.offer j X a p ∧ p ≤ α

/-- A total label attainable within the individual budgets. -/
def Available (M : Menu V G ι d) (J : Finset ι) (X : Finset V) (α : ℝ) (t : G) : Prop :=
  ∃ a : ι → G, (∀ j ∈ J, M.Cheap j X α (a j)) ∧ M.value J X a = t

/-- A rigid pattern permits only default labels at the given budget. -/
def Rigid (M : Menu V G ι d) (J : Finset ι) (X : Finset V) (α : ℝ) : Prop :=
  ∀ j ∈ J, ∀ a, M.Cheap j X α a → a = M.defaultLabel j X

omit [DecidableEq V] [AddCommGroup G] in
theorem not_rigid : ¬ M.Rigid J X α ↔
    ∃ j ∈ J, ∃ a, M.Cheap j X α a ∧ a ≠ M.defaultLabel j X := by
  simp [Rigid]

theorem Valid.cheap_default (h : M.Valid D J F) (hj : j ∈ J) (hx : X ∈ D)
    (hα : 0 ≤ α) : M.Cheap j X α (M.defaultLabel j X) :=
  ⟨0, h.defaults _ hj hx, hα⟩

theorem Valid.cheap_same (h : M.Valid D J F) (hj : j ∈ J) (hx : X ∈ D)
    (hy : Y ∈ D) (he : M.Same j X Y) {a : G} :
    M.Cheap j X α a ↔ M.Cheap j Y α a := by
  simp only [Cheap, (h.depends j hj hx hy he).2]

variable [Fintype G]

/-- Changes available at the pattern of Y. -/
def gains (M : Menu V G ι d) (Y : Finset V) (α : ℝ) (j : ι) : Finset G :=
  univ.filter fun b ↦ M.Cheap j Y α (M.defaultLabel j Y + b)

omit [DecidableEq V] in
@[simp] theorem mem_gains {b : G} :
    b ∈ M.gains Y α j ↔ M.Cheap j Y α (M.defaultLabel j Y + b) := by
  simp [gains]

omit [DecidableEq V] in
theorem Cheap.gain {a : G} (h : M.Cheap j Y α a) :
    a - M.defaultLabel j Y ∈ M.gains Y α j := by
  exact mem_gains.mpr (by simpa using h)

theorem Valid.zero_gain (h : M.Valid D J F) (hy : Y ∈ D) (hα : 0 ≤ α) :
    ∀ j ∈ J, 0 ∈ M.gains Y α j :=
  fun j hj ↦ mem_gains.mpr (by simpa using h.cheap_default hj hy hα)

omit [DecidableEq V] in
theorem Available.negative_total (hz : M.Available J Y α 0) :
    -M.total J Y ∈ sums (M.gains Y α) J := by
  obtain ⟨a, ha, he⟩ := hz
  refine mem_sums.mpr ⟨fun j ↦ a j - M.defaultLabel j Y, fun j hj ↦ (ha j hj).gain, ?_⟩
  rw [sum_sub_distrib]
  unfold total value
  unfold value at he
  calc
    _ = M.base Y + ∑ j ∈ J, a j - (M.base Y + ∑ j ∈ J, M.defaultLabel j Y) := by abel
    _ = _ := by rw [he, zero_sub]

omit [DecidableEq V] in
theorem Rigid.small (hr : M.Rigid J Y α) : (sums (M.gains Y α) J).card ≤ 1 := by
  suffices h : sums (M.gains Y α) J ⊆ {0} by simpa using card_le_card h
  intro g hg
  obtain ⟨a, ha, rfl⟩ := mem_sums.mp hg
  refine mem_singleton.mpr (sum_eq_zero fun j hj ↦ ?_)
  have he := hr j hj _ (mem_gains.mp (ha j hj))
  exact add_left_cancel (he.trans (add_zero _).symm)

/-- Reserve the designated table first. Additional reserved tables are selected
by the greedy sumset lemma. Rigidity forces the core to be empty. -/
theorem Valid.reserve (h : M.Valid D J F) (hy : Y ∈ D) (hα : 0 ≤ α) (hw : W ⊆ J)
    (hc : W.card ≤ 1) (halt : ∀ j ∈ W, ∃ a, M.Cheap j Y α a ∧ a ≠ M.defaultLabel j Y) :
    ∃ I ⊆ J, W ⊆ I ∧ I.card + 1 ≤ Fintype.card G ∧ (M.Rigid J Y α → I = ∅) ∧
      sums (M.gains Y α) I = sums (M.gains Y α) J ∧
      ∀ j ∈ J, j ∉ I → ∀ a, M.Cheap j Y α a →
        a - M.defaultLabel j Y ∈ periods (sums (M.gains Y α) J) := by
  have hz := h.zero_gain hy hα
  have hz' : ∀ j ∈ W, 0 ∈ M.gains Y α j := fun j hj ↦ hz j (hw hj)
  have hsize : W.card + 1 ≤ (sums (M.gains Y α) W).card := by
    have hzero := zero_mem_sums hz'
    rcases W.eq_empty_or_nonempty with he | ⟨j, hj⟩
    · rw [he, card_empty]
      exact card_pos.mpr ⟨0, he ▸ hzero⟩
    obtain ⟨a, ha, hne⟩ := halt j hj
    have ha' := sums_mono hz' (singleton_subset_iff.mpr hj) (mem_sums_singleton ha.gain)
    have hlt := one_lt_card.mpr ⟨_, ha', 0, hzero, sub_ne_zero.mpr hne⟩
    omega
  obtain ⟨I, hi, hwi, hcard, he, hper⟩ := select_marked_summands hz hw hc hsize
  exact ⟨I, hi, hwi, hcard.trans (card_le_univ _),
    fun hr ↦ card_eq_zero.mp (by have := hr.small; omega), he,
    fun j hj hn a ha ↦ hper j hj hn _ ha.gain⟩

/-- A correction supported on the reserved tables restores total label zero.
On the new set X their patterns agree with Y and their preliminary labels are
still the old defaults. -/
theorem Valid.restore (h : M.Valid D J F) (hy : Y ∈ D) (hx : X ∈ D) (hi : I ⊆ J)
    (hs : ∀ j ∈ I, M.Same j X Y) (a : ι → G) (ha : ∀ j ∈ J, M.Cheap j X α (a j))
    (hdef : ∀ j ∈ I, a j = M.defaultLabel j Y)
    (hc : -M.value J X a ∈ sums (M.gains Y α) I) :
    M.Available J X α 0 := by
  obtain ⟨b, hb, he⟩ := mem_sums.mp hc
  let c (j : ι) := if j ∈ I then b j else 0
  refine ⟨fun j ↦ a j + c j, fun j hj ↦ ?_, ?_⟩
  · by_cases hji : j ∈ I
    · simp [hdef j hji, c, hji]
      exact (h.cheap_same hj hx hy (hs j hji)).mpr (mem_gains.mp (hb j hji))
    simpa [c, hji] using ha j hj
  have hsum : ∑ j ∈ J, c j = ∑ j ∈ I, b j := by
    rw [← sum_subset hi (f := c) (fun j _ hj ↦ by simp [c, hj])]
    exact sum_congr rfl fun j hj ↦ by simp [c, hj]
  unfold value at he ⊢
  rw [sum_add_distrib, hsum, he, ← add_assoc, add_neg_cancel]

end GroupOptimization.Positive.Local.Menu
