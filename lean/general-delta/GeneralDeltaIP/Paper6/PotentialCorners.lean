import GeneralDeltaIP.Paper6.PotentialPublic
import GeneralDeltaIP.Paper6.PlanarSolve

/-! # Anchoring the pendant arcs and bounding the auxiliary potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Finset Matrix Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Planar

variable (D : Data)

theorem anchoring (b : Fin 3 → ℤ) (x : D.Edge → ℤ)
    (h : D.potential (fun i ↦ b (i+1)-b i) x) :
    ∃ y : D.Corner → ℤ, D.tension.gradient y = x ∧ ∀ i, y (.inr i) = b i := by
  obtain ⟨_,y,e,a⟩ := h
  refine ⟨fun i ↦ y i - y (.inr 0) + b 0,?_,?_⟩
  · ext i
    rw [← e,Graph.gradient,Graph.gradient]
    ring
  have u : y (.inr 1) - y (.inr 0) = b 1 - b 0 := a 0
  have v : y (.inr 2) - y (.inr 1) = b 2 - b 1 := a 1
  intro i
  fin_cases i <;> dsimp <;> omega

theorem private_bound (y : D.Corner → ℤ)
    (h : D.allowed D.shift (D.tension.gradient y)) (u : D.Face) :
    |y (.inl u) - y (.inr 0)| ≤ D.p := by
  have zero : D.anchor 0 = none := by simp [Data.anchor,Data.rim,Data.cut,Data.cell]
  have start : y (.inl none) = y (.inr 0) := by
    have lo : D.shift 0 ≤ y (.inr 0) - y (.inl (D.anchor 0)) := h.1 (.inr 0)
    have hi : y (.inr 0) - y (.inl (D.anchor 0)) ≤ D.shift 0 := h.2 (.inr 0)
    rw [zero,show D.shift 0 = 0 by rfl] at lo hi
    omega
  rw [← start]
  have row (a : Fin D.m) (k : ℕ) :
      |y (.inl (D.cell (D.p-k) a.val)) - y (.inl none)| ≤ k := by
    induction k with
    | zero => simp [Data.cell]
    | succ k ih =>
      by_cases hk : k < D.p
      · let r : Fin D.p := ⟨D.p - (k+1),by omega⟩
        let e := D.index (r,a,0)
        have ha : D.start e = D.cell (D.p-(k+1)) a.val := by
          simp [e,Data.start,Data.cell,show D.p - (k+1) < D.p by omega,r]
        have hb : D.stop e = D.cell (D.p-k) a.val := by
          simp [e,Data.stop,r,show D.p - (k+1) + 1 = D.p - k by omega]
        have lo : 0 ≤ y (.inl (D.stop e)) - y (.inl (D.start e)) := h.1 (.inl e)
        have hi : y (.inl (D.stop e)) - y (.inl (D.start e)) ≤ 1 := h.2 (.inl e)
        rw [ha,hb] at lo hi
        rw [abs_le] at ih ⊢
        omega
      rw [show D.p-(k+1) = D.p-k by omega]
      exact ih.trans (by omega)
  cases u with
  | none => simp
  | some u =>
    obtain ⟨r,a⟩ := u
    have h := row a (D.p-r.val)
    rw [Nat.sub_sub_self r.isLt.le] at h
    simpa [Data.cell] using h.trans (show ((D.p-r.val : ℕ):ℤ) ≤ D.p by omega)

def ordinal : D.Face → ℕ
  | none => 0
  | some x => (finProdFinEquiv x).val + 1

theorem ordinal_lt (x : D.Face) : ordinal D x < D.p*D.m+1 := by
  cases x with
  | none => exact Nat.succ_pos _
  | some x => exact Nat.succ_lt_succ (finProdFinEquiv x).isLt

theorem ordinal_inj : Function.Injective (ordinal D) := by
  intro x y h
  cases x <;> cases y <;> simp [ordinal] at h ⊢
  exact finProdFinEquiv.injective (Fin.ext h)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
