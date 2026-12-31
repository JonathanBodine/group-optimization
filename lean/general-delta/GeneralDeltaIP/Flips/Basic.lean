import GeneralDeltaChallenges.Flips

/-! # Signed changes of profit and group label -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

theorem flip_twice (Y S : Finset V) : flip Y (flip Y S) = S := by
  ext i
  by_cases h : i ∈ Y <;> simp [flip, h]

theorem flip_gain {T : Type} [AddCommGroup T] (Y D : Finset V) (w : V → T) :
    (∑ i ∈ flip Y D, w i) - (∑ i ∈ Y, w i) = ∑ i ∈ D, signed Y w i := by
  have disj : Disjoint (Y \ D) (D \ Y) :=
    disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
  have left : Y \ D = Y \ (D ∩ Y) := by ext i; simp
  have right : D = (D \ Y) ∪ (D ∩ Y) := by ext i; simp
  have split : (∑ i ∈ D, signed Y w i) =
      (∑ i ∈ D \ Y, w i) - ∑ i ∈ D ∩ Y, w i := by
    conv_lhs => rw [right]
    rw [sum_union, sub_eq_add_neg, ← sum_neg_distrib]
    · exact congrArg₂ (· + ·)
        (sum_congr rfl fun i hi ↦ ite_eq_right (mem_sdiff.mp hi).2)
        (sum_congr rfl fun i hi ↦ ite_eq_left (mem_inter.mp hi).2)
    · exact disjoint_left.mpr fun _ hi hj ↦ (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
  rw [split, flip, sum_union disj, left, sum_sdiff_eq_sub inter_subset_right]
  abel

variable {G : Graph V} {A Y U D : Finset V}

theorem flip_subset (hY : Y ⊆ A) (hD : D ⊆ A) : flip Y D ⊆ A :=
  union_subset (sdiff_subset.trans hY) (sdiff_subset.trans hD)

theorem closed.union (h : closed G A Y U) (k : closed G A Y D) : closed G A Y (U ∪ D) := by
  refine ⟨union_subset h.1 k.1, ?_⟩
  intro i hi out j hj e
  exact mem_union.mpr ((mem_union.mp hi).imp
    (fun hU ↦ h.2 i hU out j hj e) (fun hD ↦ k.2 i hD out j hj e))

theorem closed.inter (h : closed G A Y U) (k : closed G A Y D) : closed G A Y (U ∩ D) := by
  refine ⟨inter_subset_left.trans h.1, ?_⟩
  intro i hi out j hj e
  obtain ⟨hU,hD⟩ := mem_inter.mp hi
  exact mem_inter.mpr ⟨h.2 i hU out j hj e, k.2 i hD out j hj e⟩

theorem closed_of_flip (sub : D ⊆ A) (ind : Independent G (flip Y D)) : closed G A Y D := by
  refine ⟨sub, ?_⟩
  intro i hi out j hj e
  by_contra absent
  exact ind (mem_union_right _ (mem_sdiff.mpr ⟨hi,out⟩))
    (mem_union_left _ (mem_sdiff.mpr ⟨hj,absent⟩)) e

/-- Restriction to a closed subfamily preserves independence.
Old and new vertices cannot conflict by the closure condition. -/
theorem closed.independent (h : closed G A Y U) (sub : U ⊆ D)
    (old : Independent G Y) (new : Independent G (flip Y D)) :
    Independent G (flip Y U) := by
  intro i hi j hj adj
  simp only [flip, mem_union, mem_sdiff] at hi hj
  rcases hi with ⟨iY,iU⟩ | ⟨iU,iY⟩ <;> rcases hj with ⟨jY,jU⟩ | ⟨jU,jY⟩
  · exact old iY jY adj
  · exact iU (h.2 j jU jY i iY (G.sym adj))
  · exact jU (h.2 i iU iY j jY adj)
  · exact new (mem_union_right _ (mem_sdiff.mpr ⟨sub iU,iY⟩))
      (mem_union_right _ (mem_sdiff.mpr ⟨sub jU,jY⟩)) adj

end GroupOptimization.GeneralDeltaIP.Stable
