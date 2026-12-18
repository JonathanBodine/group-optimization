module

public import GroupOptimization.Local.Combine

/-!
# Growing a set with total label zero

Lemma C.2, one growth step. A designated table with two affordable
labels is preserved if requested. The number of immediate extensions needed is
the bound in Lemma C.2, with a sharper bound for rigid sets.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] {d : ℕ}
variable {D : Finset (Finset V)} {F : Finset V → ℝ} {M : Menu V G ι d}
variable {Y : Finset V} {J W : Finset ι} {α η : ℝ} {π : ι → Finset V → ℝ}

/-- The hypothesis of the one-step growth lemma. -/
def Room (M : Menu V G ι d) (D : Finset (Finset V)) (J : Finset ι)
    (Y : Finset V) (α : ℝ) : Prop :=
  (M.Rigid J Y α → Fintype.card G - 1 < (ready D Y).card) ∧
  (¬ M.Rigid J Y α → (d + 1) * (Fintype.card G - 1) < (ready D Y).card)

/-- One growth step with an optional designated table W. The affordable budget
α covers at most m uncrossings of cost dη. At most d(m−1) immediate extensions
can be blocked by the core, and none is blocked in the rigid case. -/
theorem Efficient.grow (he : M.Efficient D J η π) (h : M.Valid D J F)
    (hD : UnionInterClosed D) (hy : Y ∈ D) (hη : 0 ≤ η)
    (hα : (Fintype.card G : ℝ) * (d * η) ≤ α)
    (hzero : M.Available J Y α 0) (hroom : M.Room D J Y α)
    (hw : W ⊆ J) (hc : W.card ≤ 1)
    (halt : ∀ j ∈ W, ∃ a, M.Cheap j Y α a ∧ a ≠ M.defaultLabel j Y) :
    ∃ B ⊆ ready D Y, B.Nonempty ∧ B.card ≤ Fintype.card G ∧
      M.Available J (full Y B) α 0 ∧ ∀ j ∈ W, M.Same j (full Y B) Y := by
  obtain ⟨I, hi, hwi, hic, hrigid, heq, hper⟩ :=
    h.reserve hy (le_trans (by positivity) hα) hw hc halt
  obtain ⟨P, Q, _, hq, hpy, hd, hsame⟩ := h.pins hi Y
  have hcount := ready_avoid hD hd
  have hmany : Fintype.card G ≤ (avoid (ready D Y) Q).card := by
    by_cases hr : M.Rigid J Y α
    · rw [hrigid hr, card_empty, Nat.mul_zero] at hq
      have := hroom.1 hr
      omega
    have hle : d * I.card ≤ d * (Fintype.card G - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hl := hroom.2 hr
    rw [Nat.add_mul, Nat.one_mul] at hl
    omega
  obtain ⟨B, hb, hn, hcard, hz⟩ :=
    short_zero_sum (fun X ↦ M.total J X - M.total J Y) hmany
  have hb' : B ⊆ ready D Y := fun _ h ↦ (mem_avoid.mp (hb h)).1
  have hdis : Disjoint (full Y B) Q := disjoint_union_left.mpr ⟨hd,
    (disjoint_biUnion_left _ _ _).mpr fun _ h ↦ (mem_avoid.mp (hb h)).2⟩
  have hs := hsame (full_mem hD hy hb') (hpy.trans (subset_full ..)) hdis
  have hsize : (B.card : ℝ) * (d * η) ≤ α :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)).trans hα
  exact ⟨B, hb', hn, hcard, he.assemble h hD hy hb' hη hsize hzero hi hs heq hper hz,
    fun j hj ↦ hs j (hwi hj)⟩

/-- If nonrigidity has appeared, keep its witness by designating a table. -/
theorem Efficient.advance (he : M.Efficient D J η π) (h : M.Valid D J F)
    (hD : UnionInterClosed D) (hy : Y ∈ D) (hη : 0 ≤ η)
    (hα : (Fintype.card G : ℝ) * (d * η) ≤ α)
    (hzero : M.Available J Y α 0) (hroom : M.Room D J Y α) :
    ∃ B ⊆ ready D Y, B.Nonempty ∧ M.Available J (full Y B) α 0 ∧
      (M.Rigid J (full Y B) α → M.Rigid J Y α) := by
  have hex : ∃ W ⊆ J, W.card ≤ 1 ∧
      (∀ j ∈ W, ∃ a, M.Cheap j Y α a ∧ a ≠ M.defaultLabel j Y) ∧
      (¬ M.Rigid J Y α → W.Nonempty) := by
    by_cases hr : M.Rigid J Y α
    · exact ⟨∅, empty_subset _, by simp, by simp, fun hn ↦ (hn hr).elim⟩
    obtain ⟨j, hj, ha⟩ := not_rigid.mp hr
    exact ⟨{j}, singleton_subset_iff.mpr hj, by simp, by simpa using ha,
      fun _ ↦ singleton_nonempty _⟩
  obtain ⟨W, hw, hc, halt, hn⟩ := hex
  obtain ⟨B, hb, hne, _, hz, hsame⟩ := he.grow h hD hy hη hα hzero hroom hw hc halt
  refine ⟨B, hb, hne, hz, fun hr ↦ ?_⟩
  by_contra hbad
  obtain ⟨j, hj⟩ := hn hbad
  obtain ⟨a, ha, hneq⟩ := halt j hj
  have hu := full_mem hD hy hb
  have hcheap := (h.cheap_same (hw hj) hu hy (hsame j hj)).mpr ha
  exact hneq ((hr _ (hw hj) a hcheap).trans (h.depends _ (hw hj) hu hy (hsame j hj)).1)

end GroupOptimization.Positive.Local.Menu
