import TrimodularIP.Compression.Dialogue

/-! # Sign compression with a binary cutoff (§2.1)

The dialogue already takes a binary cutoff. Passing its bits directly
lets both the computation budget and the output width depend on the
length of that word, even when its value exceeds every dimension bound.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open Lattice
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n M : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}

theorem inputBinaryCode (hn : SP E (fun i ↦ .idx (n i)))
    (hm : SP E (fun i ↦ bits (M i).bits)) :
    SP E (fun i ↦ bits (input (n i) (M i))) := by
  open OAI.ExactQuantumFactoring.BitStackProgram in
  exact (((onesCode (hn.add hn)).append (constantCode E [false])).append hm).congr
    fun i ↦ by
      simp [input,Lattice.Bit.Driver.inputCode,prodCode,pairBits,quoteBits_eq_frame,
        unaryCode,onesFrame]

theorem allowanceBinaryCode (hn : SP E (fun i ↦ .idx (n i)))
    (hm : SP E (fun i ↦ bits (M i).bits)) :
    SP E (fun i ↦ .idx (allowance (n i) (M i))) := by
  have u : SP E (fun i ↦ .idx (M i).size) :=
    hm.len.congr fun i ↦ by rw [Nat.size_eq_bits_len]
  have exp := (((Run.const E 4).mul (hn.add (.one E))).add u).add (.const E 6)
  have prec := exp.mul (hn.add (.const E 2))
  have rr := (hn.mul ((((Run.const E 2).mul hn).add (.one E)).add (hn.mul prec))).add (.one E)
  have hl := evalCode Lattice.Bit.Driver.frameBound ((hn.add u).add (.const E 12))
  have hs := evalCode procedure.shared.bound hl
  exact (rr.mul ((hs.add ((Run.const E 18).mul hl)).add (.const E 18))).add (.const E 3)

/-- The same dialogue and comparison service as in roundCode. -/
theorem roundBinaryCode (hw : SP E (fun i ↦ .integerVector (w i)))
    (hm : SP E (fun i ↦ bits (M i).bits)) (hn : ∀ i, 0 < n i) (hp : ∀ i, 0 < M i) :
    SP E (fun i ↦ .integerVector (rounded (w i) (M i))) := by
  have h := simulate (allowanceBinaryCode hw.len hm) (inputBinaryCode hw.len hm)
    (fun i ↦ askSize (w i)) (service hw) (fun i ↦ completes (w i) (hn i) (hp i))
  exact (readCode hw.len h).congr fun i ↦ by rw [read_recovers]

/-- The bit bound from rounded_spec is polynomial in dimension and cutoff length. -/
theorem radixBinaryTime {size : Ω → ℕ} (hn : Time size n)
    (hm : Time size (fun i ↦ (M i).size)) :
    Time size (fun i ↦ radixWidth (n i) (M i) * n i) := by
  have t := (((Small.const 4).mul (hn.add (.const 1))).add hm).add (.const 6)
  exact ((hm.add (t.mul (hn.add (.const 1)))).add (.const 3)).mul hn

end GroupOptimization.TrimodularIP.PriceReduction
