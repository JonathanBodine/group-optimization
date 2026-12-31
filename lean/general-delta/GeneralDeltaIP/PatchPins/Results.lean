import GeneralDeltaChallenges.Patch
import GeneralDeltaIP.SheetPins.Results

/-! # Pinning individual values on the positive region

Apply the sheet transversal to each ring of closed tests. A reference
height isolates any positive vertex as the difference of two tests
inside the same sheet. Their sums both vanish when the pins are zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset

namespace PatchPins

variable {V : Type} [DecidableEq V] {l : ℕ} {D : Patch V l}

theorem closed (i : Fin (l+1)) (X : Finset V) (hx : D.Test i X)
    (Y : Finset V) (hy : D.Test i Y) : D.Test i (X ∪ Y) ∧ D.Test i (X ∩ Y) := by
  refine ⟨⟨union_subset hx.1 hy.1, ?_, ?_⟩,
    ⟨inter_subset_left.trans hx.1, fun v hv ↦ hx.2.1 v (mem_inter.mp hv).1, ?_⟩⟩
  · intro v hv
    exact (mem_union.mp hv).elim (hx.2.1 v) (hy.2.1 v)
  · intro v hv w arc
    rcases mem_union.mp hv with h | h
    · exact mem_union_left _ (hx.2.2 v h w arc)
    exact mem_union_right _ (hy.2.2 v h w arc)
  intro v hv w arc
  exact mem_inter.mpr ⟨hx.2.2 v (mem_inter.mp hv).1 w arc, hy.2.2 v (mem_inter.mp hv).2 w arc⟩

/-- The reference height offsets any drop in the local score along
an arc. It also strictly increases, so deleting the base vertex
preserves closure. -/
theorem isolate [Fintype V] {δ H : ℝ} (good : D.Good δ H) (ref : D.Reference δ H)
    {h : V → ℝ} (pos : D.Positive h) {v : V} (hv : 0 < h v) :
    ∃ i X, v ∈ X ∧ (∀ w ∈ X, 0 < h w) ∧ D.Test i X ∧ D.Test i (X.erase v) := by
  obtain ⟨hd, hh, cover, sheet, t, _, small, _, lip⟩ := good
  obtain ⟨i, hi⟩ := cover v
  obtain ⟨y, bound, rise⟩ := ref
  let X := univ.filter fun w ↦ 0 < h w ∧ y v ≤ y w ∧ 4*H + y v ≤ 4*D.score w i + y w
  have test : D.Test i X := by
    refine ⟨?_, fun w hw ↦ (pos w (mem_filter.mp hw).2.1).1, ?_⟩
    · intro w hw
      have level := (mem_filter.mp hw).2.2.2
      exact sheet w i (by linarith [(abs_le.mp (bound v)).1, (abs_le.mp (bound w)).2])
    intro w hw z arc
    obtain ⟨pw, yw, level⟩ := (mem_filter.mp hw).2
    have step := rise w z arc
    refine mem_filter.mpr ⟨mem_univ _, (pos w pw).2 z arc, by linarith, ?_⟩
    linarith [(abs_le.mp (lip w z arc i)).2]
  refine ⟨i, X, mem_filter.mpr ⟨mem_univ _, hv, le_rfl, by linarith⟩,
    fun w hw ↦ (mem_filter.mp hw).2.1, test, (erase_subset _ _).trans test.1,
    fun w hw ↦ test.2.1 w (mem_of_mem_erase hw), ?_⟩
  intro w hw z arc
  have mem := mem_of_mem_erase hw
  refine mem_erase.mpr ⟨?_, test.2.2 w mem z arc⟩
  rintro rfl
  linarith [(mem_filter.mp mem).2.2.1, rise w z arc]

end PatchPins

theorem patchPins : PatchPins := by
  classical
  intro l q
  obtain ⟨k, pins⟩ := sheetPins q
  refine ⟨(l+1)*k, ?_⟩
  intro G V _ _ _ size D δ H good ref g c zero
  choose P count kill using fun i ↦ pins size {X | D.Test i X}
    (by simp [Patch.Test]) (PatchPins.closed i) g c (zero i)
  refine ⟨univ.biUnion P, ?_, ?_⟩
  · simpa using card_biUnion_le_card_mul univ P k (fun i _ ↦ count i)
  intro h pos off v hv
  obtain ⟨i, X, mem, live, test, rest⟩ := PatchPins.isolate good ref pos hv
  have away : Disjoint X (P i) := disjoint_left.mpr fun w hw hp ↦
    (live w hw).ne' (off w (mem_biUnion.mpr ⟨i, mem_univ _, hp⟩))
  have all := kill i X test away
  have tail := kill i (X.erase v) rest (Disjoint.mono_left (erase_subset _ _) away)
  rwa [← add_sum_erase _ _ mem, tail, add_zero] at all

end GroupOptimization.GeneralDeltaIP.Gain
