import GeneralDeltaIP.FlowTariff.Blocks

/-! # Orienting a signed column using just its two nonzero entries -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff

open Finset Matrix
open scoped Classical

open Stable GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {src : Ω → Value}
  {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ}

theorem endpoints {V : Type} [LinearOrder V] (d : Dart V) :
    low d < high d ∧ ∀ v, d.val v ≠ 0 ↔ v = low d ∨ v = high d := by
  have diff := d.diff
  have supp : ∀ v, d.val v ≠ 0 ↔ v = d.tail.1 ∨ v = d.head.1 := by
    intro v
    by_cases h : v = d.tail.1
    · cases s : d.tail.2 <;> simp [h,Dart.val,atom,diff,sgn,s]
    by_cases g : v = d.head.1
    · cases s : d.head.2 <;> simp [Dart.val,atom,g,diff.symm,sgn,s]
    simp [Dart.val,atom,h,g]
  rcases lt_or_gt_of_ne diff with h|h
  · simp only [low,high,min_eq_left h.le,max_eq_right h.le,supp,h,and_self,iff_self,implies_true]
  simp [low,high,min_eq_right h.le,max_eq_left h.le,supp,h,or_comm]

theorem axis_ite {V : Type} [LinearOrder V] (d : Dart V) (v : V) :
    axis d v = if d.val v = 0 then 0 else if ∃ w, w < v ∧ d.val w ≠ 0 then -1 else 1 := by
  obtain ⟨lt,h⟩ := endpoints d
  by_cases g : d.val v = 0
  · have k := mt (h v).mpr (not_not.mpr g)
    simp [axis,u,g,Ne.symm (not_or.mp k).1,Ne.symm (not_or.mp k).2]
  rw [ite_eq_right g]
  rcases (h v).mp g with rfl|rfl
  · have ne : ¬∃ w, w < low d ∧ d.val w ≠ 0 := by
      rintro ⟨w,k,l⟩
      rcases (h w).mp l with rfl|rfl <;> order
    simp [axis,u,lt.ne',ne]
  rw [ite_eq_left ⟨low d,lt,(h _).mpr (.inl rfl)⟩]
  simp [axis,u,lt.ne]

theorem axisCode {d : ∀ i, Dart (Fin (n i))} {v : ∀ i, Fin (n i)}
    (a : SP E (fun i ↦ .integerVector (d i).val)) (p : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .rat (axis (d i) (v i))) := by
  have first := (a.entry p).eqQ (Run.zeroQ E)
  have prev := a.len.any (R := fun i w ↦ w < v i ∧ (d i).val w ≠ 0) fun D h j ↦
    ((j.lt (p.pull h)).conj ((((a.pull h).entry j).eqQ (Run.zeroQ D)).neg)).iff
      fun _ ↦ by simp only [Int.cast_eq_zero]; rfl
  refine (first.ite (Run.zeroQ E) (prev.ite (Run.oneQ E).negQ (Run.oneQ E))).congr fun i ↦ ?_
  rw [axis_ite]
  simp [apply_ite Value.rat]

theorem boolCode {s : Ω → Bool} (key : SP E (fun i ↦ Numbering.binary.key (s i))) :
    SP E (fun i ↦ .bit (decide (s i = true))) :=
  (key.eqFin (WalkLP.side true)).iff fun _ ↦ Numbering.binary.e.symm.injective.eq_iff

end GroupOptimization.GeneralDeltaIP.Flow.Cone.Tariff
