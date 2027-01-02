import TrimodularIP.Compression.BinaryPrice

/-! # Explicit magnitude guarantee for the timed weight reduction of §2.1 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open Polyhedra IP GroupConstrainedIP Certificates Program Short
open scoped Classical

/-- Expanding the bit bound. In particular the degree in N is n(n+2).
The coefficient in front of this power is larger than the cited one. -/
theorem explicit_magnitude (n N : ℕ) (h : 1 ≤ N) :
    2 ^ (Lattice.radixWidth n N * n) ≤ 2 ^ (4*n^3 + 15*n^2 + 15*n) * N ^ (n*(n+2)) := by
  have hN : 2 ^ N.size ≤ 2 * N := by
    cases he : N.size with
    | zero => simp; omega
    | succ k =>
      have hk : 2^k ≤ N := by
        by_contra! hh
        have := Nat.size_le.mpr hh
        omega
      rw [pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ hk
  have he : Lattice.radixWidth n N * n =
      4*n^3 + 14*n^2 + 13*n + N.size * (n*(n+2)) := by
    unfold Lattice.radixWidth Lattice.precisionExponent
    ring
  rw [he,pow_add,pow_mul]
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _))
  rw [mul_pow,← mul_assoc,← pow_add]
  exact le_of_eq (by rw [show 4*n^3 + 14*n^2 + 13*n + n*(n+2) =
    4*n^3 + 15*n^2 + 15*n by ring])

/-- The timed program, including its numerical guarantee, all signs
and the uniform operation and bit-length bounds. -/
theorem timedExplicitCompression :
    ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (w : Fractions n) (N : ℕ), 1 ≤ N →
      Runs q d e (n + N.size) (.pair (.fractions w) (bits N.bits)) fun out ↦
        ∃ u : Fin n → ℤ, out = .integerVector u ∧
          (∀ j, (u j).natAbs < 2 ^ (4*n^3 + 15*n^2 + 15*n) * N ^ (n*(n+2))) ∧ SameSigns w.val u N := by
  let D := make BinaryPrice.size BinaryPrice.input BinaryPrice.inputTime
  have h : Act D BinaryPrice.input := Act.arg _ rfl
  let accept := fun i : BinaryPrice ↦ fun out ↦
    ∃ u : Fin i.n → ℤ, out = Value.integerVector u ∧
      (∀ j, (u j).natAbs < 2 ^ (4*i.n^3 + 15*i.n^2 + 15*i.n) * i.N ^ (i.n*(i.n+2))) ∧ SameSigns i.w.val u i.N
  have ok (i : BinaryPrice) : accept i (.integerVector i.output) := by
    obtain ⟨hu,hs⟩ := i.spec
    exact ⟨_,rfl,fun j ↦ (hu j).trans_le (explicit_magnitude i.n i.N i.pos),hs⟩
  obtain ⟨q,d,e,run⟩ := Act.finish (N := BinaryPrice.size) (src := BinaryPrice.input)
    (h := BinaryPrice.inputTime) (accept := accept) (BinaryPrice.act h) ok
  exact ⟨q,d,e,fun {n} w N hN ↦ run ⟨n,w,N,hN⟩⟩

end GroupOptimization.TrimodularIP.PriceReduction
