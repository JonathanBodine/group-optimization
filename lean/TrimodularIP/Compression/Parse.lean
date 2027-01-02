import TrimodularIP.Compression.Reader

/-!
# Round trip for the LP library's signed row encoding
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



open Lattice

variable {n m : ℕ} {k : Fin n} {j : ℕ} {v : Fin n → ℤ}

def done (x : Fin m → ℤ) (v : Fin n → ℤ) (j : ℕ) :=
  ((signRowWord x).foldl consume ⟨j,none,0,v⟩).row

theorem done_succ (x : Fin (m+1) → ℤ) (v : Fin n → ℤ) (j : ℕ) :
    done x v j = done (fun t ↦ x t.succ) (charge v j (x 0)) (j+1) := by
  have he : signRowWord x = signed (x 0) ++ signRowWord (fun t ↦ x t.succ) := by
    simp [signRowWord,Contract.bitApproximation,List.ofFn_succ,signed]
  unfold done
  rw [he,List.foldl_append,read_signed]

theorem earlier (x : Fin m → ℤ) (h : k.val < j) :
    done x v j k = v k := by
  induction m generalizing j v with
  | zero => simp [done,signRowWord,Contract.bitApproximation]
  | succ m ih =>
    rw [done_succ,ih _ (by omega)]
    exact ite_eq_right h.ne

theorem applied (x : Fin m → ℤ) (i : Fin m) (h : k.val = j+i.val) :
    done x v j k = v k + x i := by
  induction m generalizing j v with
  | zero => exact i.elim0
  | succ m ih =>
    rw [done_succ]
    induction i using Fin.cases with
    | zero =>
      rw [earlier _ (by simp at h; omega)]
      exact ite_eq_left (by simpa using h)
    | succ i =>
      have he : k.val = j + 1 + i.val := by rw [Fin.val_succ] at h; omega
      rw [ih _ i he]
      simp [charge,show k.val ≠ j by omega]

theorem read_recovers (x : Fin n → ℤ) : read n (signRowWord x) = x := by
  ext k
  change done x 0 0 k = x k
  rw [applied x k (by simp),Pi.zero_apply,zero_add]

end GroupOptimization.TrimodularIP.PriceReduction
