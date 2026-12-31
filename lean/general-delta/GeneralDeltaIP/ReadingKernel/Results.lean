import GeneralDeltaChallenges.ReadingWire
import GeneralDeltaIP.Cap.Bounds

/-! # Real kernel of the signed reading equations

An odd potential vanishes at ground and is determined by its positive
literals. Its readings form the image of the incidence matrix. The left
inverse identifies this image with the kernel of the projection.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Finset Cap
open Stable.Clause (Literal)
open Stable.Box (act atLit)

variable {N m : ℕ} {A : Matrix (Fin N) (Fin m) ℤ}

private theorem kernel_odd (P : Drawing A) (x : Fin m → ℝ) :
    P.wire.Odd (readAt x) := by
  rintro (_ | ⟨i,b⟩)
  · simp [Drawing.wire, rev, readAt]
  cases b <;> simp [Drawing.wire, rev, flip, readAt, atLit, act]

private theorem kernel_potential (P : Drawing A) (p : Site m → ℝ) (odd : P.wire.Odd p) :
    ∃ x : Fin m → ℝ, p = readAt x := by
  refine ⟨fun i ↦ p (some (i,true)), ?_⟩
  funext s
  rcases s with _ | ⟨i,b⟩
  · have h : p none = -p none := odd none
    change p none = 0
    linarith
  cases b
  · exact odd (some (i,true))
  rfl

private theorem kernel_unit (i : Literal (Fin m)) (x : Fin m → ℝ) :
    (∑ j, (unit i j : ℝ) * x j) = atLit x i := by
  rw [sum_eq_single i.1]
  · cases b : i.2 <;> simp [unit, atLit, act, b]
  · intro j _ ne
    simp [unit, ne]
  simp

private theorem kernel_read (P : Drawing A) (x : Fin m → ℝ) :
    realMatrix A *ᵥ x = P.wire.read (readAt x) := by
  funext e
  change (∑ j, (A e j : ℝ) * x j) = readAt x (P.first e) - readAt x (rev (P.second e))
  have sign : readAt x (rev (P.second e)) = -readAt x (P.second e) :=
    kernel_odd P x (P.second e)
  rw [sign, sub_neg_eq_add]
  have form := P.row e
  generalize P.first e = u, P.second e = v, A e = a at form ⊢
  cases form with
  | zero => simp [readAt]
  | one i => simp [kernel_unit, readAt]
  | two i j _ => simp [add_mul, sum_add_distrib, kernel_unit, readAt]

private theorem kernel_empty (T : Matrix (Fin N) (Fin N) ℤ) :
    Fits TUFamily (restrictCols ∅ T) := by
  have bot : rowSpace (restrictCols ∅ T) = ⊥ := by
    refine eq_bot_iff.mpr fun x _ ↦ ?_
    exact (Submodule.mem_bot _).mpr (funext fun i ↦ Fin.elim0 i)
  rw [Fits, bot]
  exact rho_bot.le

theorem kernel : Kernel := by
  intro N B P left
  have proj : realMatrix B.proj = 1 - realMatrix B.A * realMatrix B.R := by
    unfold Chart.proj realMatrix
    rw [Matrix.map_sub, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact map_sub _
  have zero : realMatrix B.proj * realMatrix B.A = 0 := by
    have inv : realMatrix B.R * realMatrix B.A = 1 := by
      unfold realMatrix
      rw [← Matrix.map_mul, left, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [proj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, inv, Matrix.mul_one, sub_self]
  refine ⟨fun _ hi ↦ (notMem_empty _ hi).elim, kernel_empty _, fun x ↦ ?_⟩
  constructor
  · intro hx
    rw [proj, sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero] at hx
    refine ⟨0, readAt (realMatrix B.R *ᵥ x), fun _ _ ↦ rfl, mulVec_zero _, kernel_odd P _, ?_⟩
    rw [zero_add, ← kernel_read]
    exact hx
  rintro ⟨u,p,_,hu,odd,rfl⟩
  obtain ⟨y,rfl⟩ := kernel_potential P p odd
  rw [mulVec_add, hu, zero_add, ← kernel_read, mulVec_mulVec, zero, zero_mulVec]

end GroupOptimization.GeneralDeltaIP.Gain.Reading
