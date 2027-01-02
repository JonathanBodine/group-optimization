import GroupOptimization.DeltaModularIP.Shared.Readout.Outer

/-! # The seven readings from a ladder with the double mark in the middle -/

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Relations

private def rung (j : Fin 3) : LadderLabel := .inr (.inr (.inl j))
private def attach (t : Bool) (j : Fin 3) : LadderLabel := .inr (.inr (.inr (t,j)))

private def pins : Set LadderLabel :=
  Set.range rung ∪ {attach true 0, attach true 2, attach false 1}

private def liftMarks (m : Bits (Fin 3)) : LadderInput :=
  (m, fun v ↦ ![m 2, m 0 + m 1, m 2] v.2)

private def labels (p : Equiv.Perm (Fin 3)) : Fin 7 → LadderLabel :=
  ![.inl 0, .inl 1, .inl 2, attach true 1, attach false (p.symm 1),
    attach false (p.symm 0), .inr (.inl (false,0))]

private theorem zeros (p : Equiv.Perm (Fin 3)) (hp : p 1 = 2) (m : Bits (Fin 3)) :
    zeroAt (ladder p) pins (liftMarks m) := by
  rintro e (⟨j,rfl⟩ | he)
  · exact CharTwo.add_self_eq_zero _
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;>
      simp [ladder, attach, liftMarks, hp, bottom, top, CharTwo.add_self_eq_zero]

private theorem forced (p : Equiv.Perm (Fin 3)) (hp : p 1 = 2) (w : LadderInput)
    (h : zeroAt (ladder p) pins w) : w = liftMarks w.1 := by
  have equal : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  have same (j : Fin 3) : w.2 (false,j) = w.2 (true,j) :=
    equal _ _ (h _ (.inl ⟨j,rfl⟩))
  have left : w.2 (true,0) = w.1 2 := equal _ _ (h (attach true 0) (.inr (by simp)))
  have right : w.2 (true,2) = w.1 2 := equal _ _ (h (attach true 2) (.inr (by simp)))
  have mid : w.2 (false,1) = w.1 0 + w.1 1 := by
    have hz := h (attach false 1) (.inr (by simp))
    apply equal
    simpa [attach, ladder, hp, top] using hz
  rw [same] at mid
  refine Prod.ext rfl ?_
  funext ⟨b,j⟩
  cases b <;> fin_cases j <;> simp [same, left, right, mid, liftMarks]

private theorem readings (p : Equiv.Perm (Fin 3)) (hp : p 1 = 2) (m : Bits (Fin 3)) :
    ladder p (liftMarks m) ∘ labels p = seven m := by
  have outer (j : Fin 3) (hj : j ≠ 2) :
      ![m 2, m 0 + m 1, m 2] (p.symm j) = m 2 := by
    have ne : p.symm j ≠ 1 := fun eq ↦ hj ((p.apply_symm_apply j).symm.trans
      ((congrArg p eq).trans hp))
    generalize p.symm j = l at ne ⊢
    fin_cases l <;> simp_all
  funext i
  fin_cases i <;> simp [labels, ladder, seven, attach, bottom, top,
    outer 0 (by decide), outer 1 (by decide), liftMarks, add_comm]

theorem middle :
    open Finset Matrix Module Binary Function Cap Saturation in
    open scoped Classical in
    open Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ p : Equiv.Perm (Fin 3), p 1 = 2 → extracts (ladder p) seven := by
  intro p hp
  refine ⟨pins, labels p, ?_, fun m ↦ ⟨liftMarks m, zeros p hp m, readings p hp m⟩⟩
  intro w hw
  exact ⟨w.1, (congrArg (fun x ↦ ladder p x ∘ labels p) (forced p hp w hw)).trans
    (readings p hp w.1)⟩

end GroupOptimization.DeltaModularIP.Shared.Readout

/-! # Nonregularity of repeated cycle and ladder tests -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem inheritFlags :
    open Relations Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {X Y E M : Type} [Fintype E] [Fintype M] (f : X → Bits E) (g : Y → Bits M),
      extracts f g → ∀ k, limited f k → limited g k := inheritOf copyFlags

theorem ladderBad :
    open Relations Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ p : Equiv.Perm (Fin 3), obstructs (ladder p) := by
  intro p h
  have test : extracts (ladder p) seven := by
    by_cases center : p 1 = 2
    · exact middle p center
    · exact outer p center
  exact sevenBad (inheritFlags _ _ test 0 h)

theorem manyLadders :
    open Relations Block Replication in
    open GroupOptimization.DeltaModularIP.Shared.Flag in
    ∀ {n k : ℕ} (f : (Fin n → LadderInput) → Bits (Fin n × LadderLabel)),
      ∀ p, repeatsLadder f p → limited f k → n ≤ k := manyLaddersOf diagonal ladderBad

end GroupOptimization.DeltaModularIP.Shared.Readout

end
