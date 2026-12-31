import GeneralDeltaChallenges.PortNormalize
import GroupOptimization.TU.Basic

/-! # Fixing the signs of the three triangular port columns -/

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Matrix

variable {E : Type} {r : ℕ} {A : Table E r Bin}
    {T : Matrix (Fin (r+2)) (E ⊕ Fin 3) ℤ}

private theorem reduce_normalized (eq : T.map (Int.castRingHom Bin) = A.extended) :
    (normalize T).reduce = A := by
  have entry (i j) : (T i j : Bin) = A.extended i j := congrArg (fun M ↦ M i j) eq
  have first : (T 0 (.inr 2) : Bin) = 1 := entry 0 (.inr 2)
  have second : (T 1 (.inr 2) : Bin) = 1 := entry 1 (.inr 2)
  unfold Table.reduce
  conv_rhs => change Table.mk A.T A.a A.b
  congr 1
  · exact Matrix.ext fun i j ↦ entry i.succ.succ (.inl j)
  · funext j
    change ((T 0 (.inr 2) * T 0 (.inl j) : ℤ) : Bin) = _
    rw [Int.cast_mul,first,one_mul]
    exact entry 0 (.inl j)
  funext j
  change ((T 1 (.inr 2) * T 1 (.inl j) : ℤ) : Bin) = _
  rw [Int.cast_mul,second,one_mul]
  exact entry 1 (.inl j)

private theorem square (u : ℤˣ) : (u : ℤ) * u = 1 := by
  rcases Int.isUnit_iff.mp u.isUnit with h|h <;> rw [h] <;> decide

theorem normalize_ok : Normalize := by
  intro E _ r A T tu eq
  refine ⟨?_,reduce_normalized eq⟩
  have zero (i j) (h : A.extended i j = 0) : T i j = 0 := by
    have e : (T i j : Bin) = 0 := (congrArg (fun M ↦ M i j) eq).trans h
    obtain ⟨s,hs⟩ := tu.apply i j
    rw [← hs] at e ⊢
    revert e
    cases s <;> decide
  have unit (i j) (h : A.extended i j = 1) : IsUnit (T i j) := by
    have e : (T i j : Bin) = 1 := (congrArg (fun M ↦ M i j) eq).trans h
    obtain ⟨s,hs⟩ := tu.apply i j
    rw [← hs] at e ⊢
    rw [Int.isUnit_iff]
    revert e
    cases s <;> decide
  obtain ⟨u,hu⟩ := unit 0 (.inr 2) rfl
  obtain ⟨v,hv⟩ := unit 1 (.inr 2) rfl
  obtain ⟨a,ha⟩ := unit 0 (.inr 0) rfl
  obtain ⟨b,hb⟩ := unit 1 (.inr 1) rfl
  let row : Fin (r+2) → ℤˣ := Fin.cons u (Fin.cons v (fun _ : Fin r ↦ 1))
  let col : E ⊕ Fin 3 → ℤˣ := Sum.elim (fun _ ↦ 1) ![u*a,v*b,1]
  have signs : (normalize T).extended =
      Matrix.of (fun i j ↦ (row i : ℤ) * T i j * (col j : ℤ)) := by
    ext i j
    cases i using Fin.cases with
    | zero =>
      cases j with
      | inl j => exact (congrArg (· * T 0 (.inl j)) hu.symm).trans (mul_one _).symm
      | inr j =>
        fin_cases j
        · change 1 = (u : ℤ) * T 0 (.inr 0) * ((u*a : ℤˣ) : ℤ)
          rw [← ha]
          exact (square (u*a)).symm
        · change 0 = (u : ℤ) * T 0 (.inr 1) * _
          rw [zero 0 (.inr 1) rfl,mul_zero,zero_mul]
        · change 1 = (u : ℤ) * T 0 (.inr 2) * 1
          rw [← hu,square,mul_one]
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        cases j with
        | inl j => exact (congrArg (· * T 1 (.inl j)) hv.symm).trans (mul_one _).symm
        | inr j =>
          fin_cases j
          · change 0 = (v : ℤ) * T 1 (.inr 0) * _
            rw [zero 1 (.inr 0) rfl,mul_zero,zero_mul]
          · change 1 = (v : ℤ) * T 1 (.inr 1) * ((v*b : ℤˣ) : ℤ)
            rw [← hb]
            exact (square (v*b)).symm
          · change 1 = (v : ℤ) * T 1 (.inr 2) * 1
            rw [← hv,square,mul_one]
      | succ i =>
        cases j with
        | inl j =>
          change T i.succ.succ (.inl j) = 1 * T i.succ.succ (.inl j) * 1
          rw [one_mul,mul_one]
        | inr j =>
          change 0 = 1 * T i.succ.succ (.inr j) * _
          rw [zero i.succ.succ (.inr j) rfl,mul_zero,zero_mul]
  rw [Table.signed,signs]
  exact Polyhedra.tu_signs tu row col

end GroupOptimization.GeneralDeltaIP.PortChart
