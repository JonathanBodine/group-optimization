import OAI.Computability.QuantumFactoring.BitStackRationalDivision
import OAI.Optimization.LinearProgramming.PriceGame.ControlScalarMachine
import OAI.Optimization.LinearProgramming.PriceGame.MarketContextMap
import OAI.Optimization.LinearProgramming.OracleSpec.ArithmeticEncoding

/-! Binary products and the small-discount parameters. The exponent and factorial
argument are both supplied in unary. Each intermediate binary product fits in
the combined length of the factors that have actually been read. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Games
namespace Stochastic
namespace Preprocess

open OracleSpec ExactQuantumFactoring.BitStackProgram Procedure

private theorem productFold (xs : List ℕ) (b : ℕ) :
    xs.foldl (fun acc x => acc*x) b = b*xs.prod := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_assoc]

private theorem productFold_width (xs : List ℕ) (b : ℕ) :
    (xs.foldl (fun acc x => acc*x) b).bits.length ≤ b.bits.length + (listCode Nat.bits xs).length := by
  induction xs generalizing b with
  | nil => simp [listCode]
  | cons x xs ih =>
    have h := bits_length_mul b x
    have ht := ih (b*x)
    rw [List.foldl_cons,listCode_length_cons]
    omega

noncomputable def productP : Procedure (listCode Nat.bits) Nat.bits List.prod := by
  let step : Procedure (prodCode Nat.bits Nat.bits) Nat.bits (fun t => t.2*t.1) :=
    binaryMul.comp (swap Nat.bits Nat.bits)
  let loop := foldList 0 step Polynomial.X (by
    intro xs b i
    rw [Polynomial.eval_X]
    have h := productFold_width (xs.take i) b
    have ht := listCode_length_take_le Nat.bits i xs
    change ((xs.take i).foldl (fun a x => a*x) b).bits.length ≤ _
    omega)
  apply (loop.comp ((identity (listCode Nat.bits)).pair (constant _ Nat.bits 1))).congrFun
  intro xs
  change xs.foldl (fun a x => a*x) 1 = _
  simp [productFold]

private theorem factorial_range (n : ℕ) : ((List.range n).map Nat.succ).prod = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,ih,Nat.factorial_succ,Nat.mul_comm]

/-- Compute the factorial by writing the successive factors in binary and multiplying. -/
noncomputable def factorialP : Procedure unaryCode Nat.bits Nat.factorial := by
  let vals := (listMap 0 0 successor).comp PriceGame.Control.Native.addressRangeP
  apply (productP.comp vals).congrFun
  exact factorial_range

private theorem constant_range_prod (b n : ℕ) : ((List.range n).map fun _ => b).prod = b^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,pow_succ]

/-- A binary base with an input-supported unary exponent. -/
noncomputable def powerP : Procedure (prodCode unaryCode Nat.bits) Nat.bits (fun t => t.2^t.1) := by
  let row := tabulate (f := fun (b : ℕ) (_ : ℕ) => b) 0 (second unaryCode Nat.bits)
  exact (productP.comp row).congrFun (fun t => constant_range_prod t.2 t.1)

end Preprocess
end Stochastic
end Games
end LinearProgramming
end Optimization
end OAI
