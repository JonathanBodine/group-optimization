import GeneralDeltaIP.ReadingGround.Basic

/-! # Integral left inverses exclude ungrounded components

The indicator of the ungrounded variables gives even readings on every
edge. An integral left inverse then makes the indicator itself even.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Finset Matrix
open Stable.Box (act atLit)
open Paths
open scoped Classical

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ} (P : Drawing A)

private noncomputable def signal (i : Fin m) : ℤ :=
  if anchored P.wire (some (i,true)) then 0 else 1

private theorem opposite (i : Fin m) :
    anchored P.wire (some (i,false)) ↔ anchored P.wire (some (i,true)) :=
  Paths.reverse P.wire (some (i,true))

private theorem magnitude (v : Site m) :
    |readAt (signal P) v| = if anchored P.wire v then 0 else 1 := by
  have root : anchored P.wire none := ⟨0, .root rfl⟩
  rcases v with _|⟨i,b⟩
  · simp [readAt, root]
  cases b <;> by_cases h : anchored P.wire (some (i,true)) <;>
    simp [readAt, atLit, act, signal, opposite P i, h]

private theorem even_read (e : Fin N) : 2 ∣ (A *ᵥ signal P) e := by
  have same : |readAt (signal P) (P.wire.dst e)| = |readAt (signal P) (P.wire.src e)| := by
    rw [magnitude, magnitude, along]
  rw [integralRead A P]
  rcases abs_eq_abs.mp same with h|h
  · rw [h, sub_self]
    exact dvd_zero _
  rw [h, sub_eq_add_neg, ← two_mul]
  exact dvd_mul_right _ _

theorem ground : Ground := by
  intro N m A P R left
  have even (i : Fin m) : 2 ∣ signal P i := by
    have eq : R *ᵥ (A *ᵥ signal P) = signal P := by rw [mulVec_mulVec, left, one_mulVec]
    rw [← eq]
    change 2 ∣ ∑ e, R i e * (A *ᵥ signal P) e
    exact dvd_sum fun e _ ↦ dvd_mul_of_dvd_right (even_read P e) _
  have pos (i) : anchored P.wire (some (i,true)) := by
    by_contra h
    have eq := even i
    simp [signal, h] at eq
  have all (v : Site m) : anchored P.wire v := by
    rcases v with _|⟨i,b⟩
    · exact ⟨0, .root rfl⟩
    cases b
    · exact (opposite P i).mpr (pos i)
    exact pos i
  unfold anchored at all
  choose len paths using all
  exact ⟨univ.sup len, fun v ↦ ⟨len v, le_sup (mem_univ v), paths v⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading
