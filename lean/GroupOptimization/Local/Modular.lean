module

public import GroupOptimization.Local.Ready

/-!
# Representing modular valuations by element labels

A modular valuation on a finite ring family is additive above its bottom element.
We peel off one immediate extension of the bottom, labeling a single representative
of the whole block, and recurse on the upper interval.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local

open Finset
open scoped Classical

variable {V G : Type*} [DecidableEq V] [AddCommGroup G]
variable {D : Finset (Finset V)} {B : Finset V} {b : Finset V → G}

/-- Representation relative to a bottom element B. All labels on B vanish. -/
theorem Modular.represent (hb : Modular D b) (hD : UnionInterClosed D)
    (hB : B ∈ D) (hl : ∀ X ∈ D, B ⊆ X) :
    ∃ g : V → G, (∀ v ∈ B, g v = 0) ∧ ∀ X ∈ D, b X - b B = ∑ v ∈ X, g v := by
  induction D using Finset.strongInductionOn generalizing B with
  | _ D ih =>
    by_cases hn : ∃ X ∈ D, B ⊂ X
    · obtain ⟨X, hx, hs⟩ := hn
      obtain ⟨A, ha, _⟩ := ready_between hx hs
      obtain ⟨had, hba, hmin⟩ := mem_ready.mp ha
      obtain ⟨u, hua, hub⟩ := exists_of_ssubset hba
      let E := D.filter fun Z ↦ A ⊆ Z
      have he : E ⊂ D := ⟨filter_subset _ _, fun h ↦ hba.2 (mem_filter.mp (h hB)).2⟩
      have heD : UnionInterClosed E := by
        constructor
        · intro S T h1 h2
          exact mem_filter.mpr ⟨hD.union (he.1 h1) (he.1 h2),
            (mem_filter.mp h1).2.trans subset_union_left⟩
        intro S T h1 h2
        exact mem_filter.mpr ⟨hD.inter (he.1 h1) (he.1 h2),
          subset_inter (mem_filter.mp h1).2 (mem_filter.mp h2).2⟩
      have heb : Modular E b := fun _ _ h1 h2 ↦ hb (he.1 h1) (he.1 h2)
      obtain ⟨g, hg, hsum⟩ := ih E he heb heD (mem_filter.mpr ⟨had, Subset.rfl⟩)
        (fun Z hz ↦ (mem_filter.mp hz).2)
      refine ⟨fun v ↦ g v + if v = u then b A - b B else 0, ?_, ?_⟩
      · intro v hv
        simp [hg v (hba.1 hv), ne_of_mem_of_not_mem hv hub]
      intro Y hy
      have hu : Y ∪ A ∈ E := mem_filter.mpr ⟨hD.union hy had, subset_union_right⟩
      have heq : (∑ v ∈ Y, g v) = b (Y ∪ A) - b A := by
        rw [hsum _ hu]
        apply sum_subset subset_union_left
        intro v hv hmiss
        exact hg v ((mem_union.mp hv).resolve_left hmiss)
      rw [sum_add_distrib, heq]
      have hval := hb hy had
      by_cases h : u ∈ Y
      · have hay : A ⊆ Y :=
          (ready_forced hD ha hy hB hua h hub).trans (union_subset (hl _ hy) Subset.rfl)
        rw [union_eq_left.mpr hay]
        simp [h]
      have hi : Y ∩ A = B := by
        have hsub := subset_inter (hl _ hy) hba.1
        refine Subset.antisymm ?_ hsub
        by_contra hbad
        have hforce := hmin _ (hD.inter hy had) ⟨hsub, hbad⟩ inter_subset_right
        exact h (inter_eq_right.mp hforce hua)
      rw [hi] at hval
      have hzero : (∑ v ∈ Y, if v = u then b A - b B else 0) = 0 := by simp [h]
      rw [hzero, add_zero]
      calc
        b Y - b B = b Y + b A - b B - b A := by abel
        _ = b (Y ∪ A) - b A := by rw [← hval]; abel
    refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun X hx ↦ ?_⟩
    have hxb : X ⊆ B := by
      by_contra hbad
      exact hn ⟨X, hx, hl _ hx, hbad⟩
    simp [Subset.antisymm hxb (hl _ hx)]

/-- A normalized modular valuation on a ring family containing the empty set
is a sum of element labels, with no extension assumptions on the valuation. -/
theorem Modular.additive (hb : Modular D b) (hD : UnionInterClosed D)
    (h0 : ∅ ∈ D) (hz : b ∅ = 0) : ∃ g : V → G, ∀ X ∈ D, b X = ∑ v ∈ X, g v := by
  obtain ⟨g, _, h⟩ := hb.represent hD h0 (fun _ _ ↦ empty_subset _)
  exact ⟨g, fun X hx ↦ by simpa [hz] using h X hx⟩

end GroupOptimization.Positive.Local
