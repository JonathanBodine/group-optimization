import GeneralDeltaChallenges.IntervalPins

/-! # Translating the bottom of a safe interval to the empty set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.IntervalPins

open Finset GroupOptimization.Positive
open scoped Classical

variable {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V]
  {D : CutSystem I V G} {X Y Z W U : Finset V}

theorem join (hX : X ∈ D.L) (hY : Y ∈ D.L) : X ∪ Y ∈ D.L :=
  D.ring.supClosed hX hY

theorem meet (hX : X ∈ D.L) (hY : Y ∈ D.L) : X ∩ Y ∈ D.L :=
  D.ring.infClosed hX hY

/-- If every choice is ineffective, changing one label cannot change
its value component. -/
theorem fixed [Fintype I] (quiet : ¬ D.Effective X) {a : I → Tag G} (ha : D.Admits X a)
    (i : I) (b : Tag G) (hb : b ∈ D.A i X) : b.2 = (a i).2 := by
  let c := Function.update a i b
  have ok : D.Admits X c := by
    intro j
    by_cases eq : j = i
    · simpa [c, eq] using hb
    simpa [c, eq] using ha j
  have val (f : I → Tag G) (hf : D.Admits X f) : (∑ j, (f j).2) = 0 :=
    by_contra fun nz ↦ quiet ⟨f, hf, nz⟩
  have eq := (val c ok).trans (val a ha).symm
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j ↦ (a j).2) (mem_univ i)] at eq
  have rest : (∑ j ∈ univ.erase i, (c j).2) = ∑ j ∈ univ.erase i, (a j).2 :=
    sum_congr rfl fun j hj ↦ by simp [c, ne_of_mem_erase hj]
  rw [rest, add_right_inj] at eq
  simpa [c] using eq

/-- Translation by X may keep redundant bits of X. Every interval
member Z is also represented by the canonical difference Z ∖ X. -/
def shifted (D : CutSystem I V G) (X Y : Finset V) : Finset (Finset V) :=
  univ.filter fun U ↦ X ∪ U ∈ D.L ∧ U ⊆ Y

theorem mem_shift : U ∈ shifted D X Y ↔ X ∪ U ∈ D.L ∧ U ⊆ Y := by simp [shifted]

theorem shift_ring : RingFamily (shifted D X Y) := by
  constructor
  · intro U hu W hw
    obtain ⟨mu, su⟩ := mem_shift.mp hu
    obtain ⟨mw, sw⟩ := mem_shift.mp hw
    refine mem_shift.mpr ⟨?_, union_subset su sw⟩
    have eq : X ∪ (U ∪ W) = (X ∪ U) ∪ (X ∪ W) := by ext; simp; tauto
    rw [eq]
    exact join mu mw
  intro U hu W hw
  obtain ⟨mu, su⟩ := mem_shift.mp hu
  obtain ⟨mw, _⟩ := mem_shift.mp hw
  refine mem_shift.mpr ⟨?_, (inter_subset_left.trans su)⟩
  rw [union_inter_distrib_left]
  exact meet mu mw

theorem shift_depends (i : I) (hu : U ∈ shifted D X Y) (hw : W ∈ shifted D X Y)
    (eq : U ∩ D.scope i = W ∩ D.scope i) :
    D.A i (X ∪ U) = D.A i (X ∪ W) := by
  apply D.depends i _ (mem_shift.mp hu).1 _ (mem_shift.mp hw).1
  rw [union_inter_distrib_right, union_inter_distrib_right, eq]

theorem shift_uncross (i : I) (hu : U ∈ shifted D X Y) (hw : W ∈ shifted D X Y)
    {a b : Tag G} (ha : a ∈ D.A i (X ∪ U)) (hb : b ∈ D.A i (X ∪ W)) :
    ∃ c ∈ D.A i (X ∪ (U ∩ W)), ∃ d ∈ D.A i (X ∪ (U ∪ W)), c + d = a + b := by
  have eq : X ∪ (U ∪ W) = (X ∪ U) ∪ (X ∪ W) := by ext; simp; tauto
  rw [union_inter_distrib_left, eq]
  exact D.uncross i _ (mem_shift.mp hu).1 _ (mem_shift.mp hw).1 _ ha _ hb

end GroupOptimization.GeneralDeltaIP.Packing.IntervalPins
