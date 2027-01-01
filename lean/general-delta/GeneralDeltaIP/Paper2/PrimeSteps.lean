import GeneralDeltaIP.Paper2.PrimePivot

/-! # Choosing pivots in a fixed order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

open Finset Matrix Module Cap Saturation GroupConstrainedIP GroupSFM GroupSFM.Machine
open OddPivot Function
open scoped Classical

variable {r n p : ℕ}
variable {H : Matrix (Fin r) (Fin n) ℤ} {I : Fin r → Fin n}

private theorem step_cases (A : Matrix (Fin r) (Fin n) ℚ) (I : Fin r → Fin n) :
    (ready A ∧ advance A I = I) ∨
    ∃ i j, bad (A i j) ∧ advance A I = update I i j := by
  by_cases live : (rows A).Nonempty
  · let i := (rows A).min' live
    have hi : i ∈ rows A := min'_mem _ _
    have opts : (options A i).Nonempty := (mem_filter.mp hi).2
    let j := (options A i).min' opts
    have hj : j ∈ options A i := min'_mem _ _
    refine Or.inr ⟨i, j, (mem_filter.mp hj).2, ?_⟩
    funext k
    have picked : StarCode.step ∅ (rows A) = {i} := by
      rw [StarCode.step, dite_eq_left live]
      rfl
    by_cases eq : k = i
    · subst k
      simp [advance, picked, ForestCode.prefer, opts, j]
    · simp [advance, picked, eq]
  · refine Or.inl ⟨?_, ?_⟩
    · intro i j h
      exact live ⟨i, mem_filter.mpr ⟨mem_univ _, ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩⟩⟩
    · funext k
      simp [advance, StarCode.step, live]

/-- Reuse the binary pivot selector by recording a failing entry as 1/2. -/
def flag (p : ℕ) (q : ℚ) := if p ∣ q.den then (1/2 : ℚ) else 0

theorem flag_iff (p : ℕ) (q : ℚ) : bad (flag p q) ↔ p ∣ q.den := by
  unfold flag
  split
  · exact iff_of_true (by norm_num [bad,div_eq_mul_inv,Rat.den_inv]) ‹_›
  · exact iff_of_false (by unfold bad; decide) ‹_›

def flags (p : ℕ) (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :=
  (chart H I).map (flag p)

def walk (p : ℕ) (H : Matrix (Fin r) (Fin n) ℤ) (I : Fin r → Fin n) :
    ℕ → Fin r → Fin n
  | 0 => I
  | t+1 => let J := walk p H I t; advance (flags p H J) J

theorem progress (hp : p.Prime) (v : valid H I) (t : ℕ) :
    let J := walk p H I t
    valid H J ∧ (ready (flags p H J) ∨
      (magnitude H J).factorization p + t ≤ (magnitude H I).factorization p) := by
  induction t with
  | zero => exact ⟨v,Or.inr le_rfl⟩
  | succ t ih =>
    obtain ⟨ok,alt⟩ := ih
    rw [walk]
    dsimp only
    rcases step_cases (flags p H (walk p H I t)) (walk p H I t) with
      ⟨done, fixed⟩ | ⟨i, j, fail, move⟩
    · rw [fixed]
      exact ⟨ok, Or.inl done⟩
    · rw [move]
      obtain ⟨next, lt⟩ := decrease hp ok ((flag_iff _ _).mp fail)
      have := alt.resolve_left fun done ↦ done i j fail
      exact ⟨next, Or.inr (by omega)⟩

theorem finish (hp : p.Prime) (v : valid H I) :
    let J := walk p H I (fuel H + 1)
    correct H p (.pair (indices J) (matrix (chart H J))) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ok,alt⟩ := progress hp v (fuel H + 1)
  have h := bound hp v
  have done := alt.resolve_right (by omega)
  exact reduce_ok (p := p) H _ ok fun i j h ↦ done i j ((flag_iff p _).mpr h)

end GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart
