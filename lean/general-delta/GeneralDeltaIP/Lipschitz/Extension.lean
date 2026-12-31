import GeneralDeltaChallenges.Lipschitz
import GeneralDeltaIP.Packing.Basic

/-! # Lifting one added binary row

After the new coefficient has been cleared, dropping it preserves both
the cocycle and the pairing with every cycle.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Matrix Binary Submodule

variable {ι : Type} {r : ℕ} {A : Matrix (Fin r) ι ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {v : ι → ZMod 2}

def extendRow (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) : Matrix (Fin (r+1)) ι ℤ :=
  Matrix.of (Fin.cons (digits v) A.row)

private theorem extendRow_rows :
    ((extendRow A v).map (Int.castRingHom (ZMod 2))).row =
      Fin.cons v (A.map (Int.castRingHom (ZMod 2))).row := by
  funext i j
  cases i using Fin.cases <;> simp [extendRow]

theorem extendRow_space (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2) :
    Binary.rowSpace (extendRow A v) = Binary.rowSpace A ⊔ span (ZMod 2) {v} := by
  rw [Binary.rowSpace, extendRow_rows, Fin.range_cons, span_insert, sup_comm]
  rfl

theorem Lifts.extendRow (h : Lifts A U) (hv : v ∉ U) :
    Lifts (Triangular.extendRow A v) (U ⊔ span (ZMod 2) {v}) := by
  constructor
  · rw [extendRow_rows, linearIndependent_finCons]
    exact ⟨h.1, fun hm => hv (h.2 ▸ (show v ∈ Binary.rowSpace A from hm))⟩
  · rw [extendRow_space, h.2]

theorem cocycle_tail (A : Matrix (Fin r) ι ℤ) (v : ι → ZMod 2)
    {t : Fin (r+1) → ZMod 2} (h : t 0 = 0) :
    cocycle A (fun i => t i.succ) = cocycle (extendRow A v) t := by
  funext j
  simp [cocycle, vecMul, dotProduct, Fin.sum_univ_succ, h, extendRow]

theorem pairing_tail [Fintype ι] (A : Matrix (Fin r) ι ℤ) (v x : ι → ZMod 2)
    {t : Fin (r+1) → ZMod 2} (h : t 0 = 0) :
    pairing A x (fun i => t i.succ) = pairing (extendRow A v) x t := by
  simp [pairing, dotProduct, halfCycle, mulVec, Fin.sum_univ_succ, h, extendRow]

end GroupOptimization.GeneralDeltaIP.Triangular
