import GeneralDeltaChallenges.FlagLaws
import GeneralDeltaIP.FlagConcat.Results
import GeneralDeltaIP.FlagLipschitz.Results
import GeneralDeltaIP.Minors.Basic
import GeneralDeltaIP.Cost.Basic

/-! # Detecting regularity by a single flag -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flag

open Finset Matrix Module Binary
open scoped Classical

variable {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))

omit [Fintype ι] in
/-- Read the grade on the entire ground set back on the original labels. -/
theorem regular_of_full_grade (h : Regular (grade U ∅ Set.univ)) : Regular U := by
  let p : ι → ↥((Set.univ : Set ι) \ ∅) := fun i ↦ ⟨i,by simp⟩
  have he : Replication.copies (grade U ∅ Set.univ) p = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Replication.mem_copies.mp hx
      obtain ⟨z,hz,_,hz'⟩ := mem_grade.mp hy
      exact (show z = Replication.read (ZMod 2) p y from funext fun i ↦ hz' (p i)) ▸ hz
    intro hx
    exact Replication.mem_copies.mpr
      ⟨_,mem_grade.mpr ⟨x,hx,by simp,fun _ ↦ rfl⟩,rfl⟩
  exact he ▸ Replication.regular p h

theorem vanishing : Vanishing := by
  intro ι _ U
  constructor
  · intro hz
    apply regular_of_full_grade
    by_contra hn
    let F := fun i : ℕ ↦ if i = 0 then (∅ : Set ι) else Set.univ
    have hm : Monotone F := by
      intro i j hij
      by_cases hi : i = 0
      · simp [F,hi]
      have hj : j ≠ 0 := by omega
      simp [F,hj]
    have h : 0 ∈ bad U F 1 := Finset.mem_filter.mpr ⟨by simp,by simpa [F] using hn⟩
    exact Nat.not_lt_zero _ ((Finset.card_pos.mpr ⟨_,h⟩).trans_le
      ((bad_le U le_rfl hm (by simp [F]) (by simp [F])).trans_eq hz))
  intro hr
  obtain ⟨k,F,_,hm,_,_,he⟩ := nonregularity_mem U
  rw [← he,Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem fun i hi ↦
    (Finset.mem_filter.mp hi).2 (regular_grade U (hm (Nat.le_succ i)) hr)

theorem concat_compl (S : Set ι) :
    nonregularity (project U Sᶜ) + nonregularity (sectionSpace U S) ≤ nonregularity U := by
  have h := concat U Sᶜ
  rwa [compl_compl] at h

theorem monotonicity : Monotonicity := by
  intro ι κ _ U V h
  induction h with
  | refl => exact le_rfl
  | @project κ Y h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (Nat.le_add_right _ _).trans ((concat Y S).trans ih)
  | @sectionSpace κ Y h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (Nat.le_add_left _ _).trans ((concat_compl Y S).trans ih)

theorem nonregularity_le_cost : nonregularity U ≤ regularCost U := by
  obtain ⟨R,hr,he⟩ := exists_min_cost U
  have h := lipschitz U R
  rwa [(vanishing R).mpr hr,zero_add,he] at h

theorem lowerBound : LowerBound := fun U ↦
  (nonregularity_le_cost U).trans (regularCost_le_twice_regularDistance U)

end GroupOptimization.GeneralDeltaIP.Flag
