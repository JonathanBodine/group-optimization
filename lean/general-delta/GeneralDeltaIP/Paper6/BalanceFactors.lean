import GeneralDeltaIP.Paper6.BalanceClip
import GroupOptimization.LP.Product

/-! # Computing the fixed-depth Fourier–Motzkin bounds and dilation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical

variable {Ω : Type} {E : Env Ω} {J : Ω → Task} {m : Ω → ℕ}

theorem growCode (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .idx (grow (m i))) :=
  hm.add (((Run.const E 2).mul hm).mul hm)

theorem boundCode (n : ℕ) (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .idx (bound n (m i))) := by
  induction n generalizing m with
  | zero => exact hm
  | succ n ih => exact ih (growCode hm)

theorem prod_factorial (n : ℕ) : ∏ j : Fin n, ((j.val+1 : ℕ) : ℚ) = n.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ ((k+1:ℕ):ℚ))]
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,mul_comm]

theorem factorialCode (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .rat ((m i).factorial : ℚ)) := by
  refine (hm.prodQ (x := fun _ j ↦ ((j.val+1 : ℕ):ℚ))
    (fun D _ j ↦ (j.add (Run.one D)).castQ)).congr ?_
  intro i
  rw [prod_factorial]

theorem dilationCode (n : ℕ) (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .rat (dilation n (m i) : ℚ)) := by
  induction n generalizing m with
  | zero => exact (Run.oneQ E).congr fun _ ↦ by simp [dilation]
  | succ n ih =>
    exact ((factorialCode hm).mulQ (ih (growCode hm))).congr fun _ ↦ by
      simp [dilation]

theorem widthCode (arg : SP E (fun i ↦ menus (J i).T (J i).L.e)) :
    SP E (fun i ↦ .idx (J i).width) :=
  (arg.len.sumIdx (x := fun i j ↦ ((J i).T j).size)
    (fun _ l j ↦ ((arg.pull l).get (i := fun u ↦ u.2) j).len)).add (Run.one E)

theorem capCode (arg : SP E (fun i ↦ menus (J i).T (J i).L.e)) :
    SP E (fun i ↦ .idx (J i).cap) :=
  ((Run.const E 3).mul (widthCode arg)).add (Run.one E)

theorem entriesCode (arg : SP E (fun i ↦ menus (J i).T (J i).L.e)) :
    SP E (fun i ↦ .idx (J i).entries) :=
  (arg.len.add (Run.one E)).mul (widthCode arg)

theorem cutoffCode (g : ℕ) (arg : SP E (fun i ↦ menus (J i).T (J i).L.e)) :
    SP E (fun i ↦ .idx ((J i).cutoff g)) :=
  ((entriesCode arg).mul (boundCode (27*g) (capCode arg))).add (Run.one E)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
