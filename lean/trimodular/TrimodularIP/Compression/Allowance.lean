import TrimodularIP.Compression.Input

/-!
# Computing the dialogue budget
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



open Lattice

def rounds (n M : ℕ) := n * (2*n+1+n*searchPrecision n M) + 1

def allowance (n M : ℕ) :=
  let L := Lattice.Bit.Driver.frameBound.eval (n + M.size + 12)
  rounds n M * (procedure.shared.bound.eval L + 18 * L + 18) + 3

variable {Ω : Type} {E : Env Ω} {n M : Ω → ℕ}

theorem evalCode (p : Polynomial ℕ) (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .idx (p.eval (n i))) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa only [Polynomial.eval_add] using ha.add hb
  | monomial k a =>
    simpa only [Polynomial.eval_monomial] using (Run.const E a).mul (hn.powIndex k)

/-- This budget is computed from the dimension and the cutoff.
No aspect of the original prices enters the iteration bound. -/
theorem allowanceCode (hn : SP E (fun i ↦ .idx (n i)))
    (hm : SP E (fun i ↦ .idx (M i))) :
    SP E (fun i ↦ .idx (allowance (n i) (M i))) := by
  have u : SP E (fun i ↦ .idx (M i).size) :=
    (binaryCode hm).len.congr fun i ↦ by rw [Nat.size_eq_bits_len]
  have exp := ((((Run.const E 4).mul (hn.add (.one E))).add u).add (.const E 6))
  have prec := exp.mul (hn.add (.const E 2))
  have rr := (hn.mul ((((Run.const E 2).mul hn).add (.one E)).add (hn.mul prec))).add (.one E)
  have hl := evalCode Lattice.Bit.Driver.frameBound ((hn.add u).add (.const E 12))
  have hs := evalCode procedure.shared.bound hl
  exact (rr.mul ((hs.add ((Run.const E 18).mul hl)).add (.const E 18))).add (.const E 3)

theorem radixTime {size : Ω → ℕ} (hn : Time size n) (hm : Time size M) :
    Time size (fun i ↦ radixWidth (n i) (M i) * n i) := by
  have hs := hm.mono (fun i ↦ Nat.size_le_self (M i))
  have t := (((Small.const 4).mul (hn.add (.const 1))).add hs).add (.const 6)
  exact ((hs.add (t.mul (hn.add (.const 1)))).add (.const 3)).mul hn

end GroupOptimization.TrimodularIP.PriceReduction
