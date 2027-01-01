import GeneralDeltaIP.Paper6.ChartLiftCases

/-! # Fixed-potential replacement on the original physical columns -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Charts

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign
open scoped Classical

variable {n p k d : ℕ} {V : Type} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}

theorem normalize_at [Nonempty V] {m : ℕ} {s t : Fin m → ℚ}
    (given : Given T a b s t) (conn : linked (dual (Cap.rowSpace T)))
    (hi : IsUnit (T.submatrix id I).det) (u v : Fin 3 → V)
    (sum : ∀ x : V → ℚ, diff u v x 2 = diff u v x 0 + diff u v x 1)
    (onto : ∀ s t : ℚ, (a = 0 → s = 0) → (b = 0 → t = 0) →
      ∃ x, diff u v x 0 = s ∧ diff u v x 1 = t) :
    Replaces T a b u v := by
  cases given with
  | none tu full => exact replace_none u v hi conn tu full
  | edge a s tu full =>
    obtain ⟨x,hx⟩ := full.mulVec_surjective (1 : Fin (p+1) → ℚ)
    have ne := nonzero_row (a := a) (x := x) (congrFun hx 0)
    obtain ⟨w,hw,_⟩ := onto 1 0 (fun h ↦ (ne h).elim) (fun _ ↦ rfl)
    apply replace_edge hi conn tu full
    intro eq
    simp [diff,eq] at hw
  | pair a b s t tu full =>
    obtain ⟨x,hx⟩ := full.mulVec_surjective (1 : Fin (p+2) → ℚ)
    have na := nonzero_row (a := a) (x := x) (congrFun hx 0)
    have nb := nonzero_row (a := b) (x := x) (congrFun hx (Fin.succ 0))
    obtain ⟨ab,bc,joint⟩ := chain sum fun s t ↦
      onto s t (fun h ↦ (na h).elim) (fun h ↦ (nb h).elim)
    rcases joint with ⟨eq,ac⟩ | ⟨eq,ac⟩
    · exact replace_pair hi conn tu full ab bc ac eq
    obtain ⟨tu',full'⟩ := swap_layout tu full
    apply reverse_pair
    exact replace_pair hi conn tu' full' bc ab ac eq

theorem normalize [Nonempty V] {r : ℕ} (B : Board (Fin n) r) (valid : B.Valid)
    (u v : Fin 3 → V)
    (info : ∀ x : V → ℚ, diff u v x 2 = diff u v x 0 + diff u v x 1 ∧
      (B.a = 0 → diff u v x 0 = 0) ∧ (B.b = 0 → diff u v x 1 = 0))
    (onto : ∀ s t : ℚ, (B.a = 0 → s = 0) → (B.b = 0 → t = 0) →
      ∃ x, diff u v x 0 = s ∧ diff u v x 1 = t) :
    Replaces B.T B.a B.b u v := by
  have given := valid.model (0 : Fin 0 → ℚ) 0 (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨tu,full⟩ := private_rows given
  obtain ⟨I,hi⟩ := square_iff.mp full
  exact normalize_at given valid.linked (unit_square tu I hi) u v (fun x ↦ (info x).1) onto

end GroupOptimization.GeneralDeltaIP.Paper.S6.Charts
