import TrimodularIP.Compression.BinaryCutoff
import TrimodularIP.Compression.RationalSign
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Call

/-! # Binary-cutoff version of the §2.1 weight subroutine

Only the dimension and the number of bits of N enter the time bound.
The output uses the bound proved for the imported comparison program.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open Polyhedra IP GroupConstrainedIP Certificates Program Short
open scoped Classical

structure BinaryPrice where
  n : ℕ
  w : Fractions n
  N : ℕ
  pos : 1 ≤ N

namespace BinaryPrice

def size (i : BinaryPrice) := i.n + i.N.size

def input (i : BinaryPrice) := Value.pair (.fractions i.w) (bits i.N.bits)

def output (i : BinaryPrice) := if i.n = 0 then i.w.num else rounded (clearVec i.w) i.N

theorem inputTime : Time size (fun i ↦ i.input.words) := by
  have ht : Time size n := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hs : Time size (fun i ↦ i.N.size) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have hb : Time size (fun i ↦ (bits i.N.bits).words) :=
    ((hs.add hs).add (.const 1)).mono fun i ↦ words_bits (by rw [Nat.size_eq_bits_len])
  have h := (ht.add ht).add (.const 1)
  simp only [input,Value.fractions,Value.words,Value.integerVector,Value.rats_words]
  exact (((h.add h).add (.const 1)).add hb).add (.const 1)

theorem widthTime : Time size (fun i ↦ Lattice.radixWidth i.n i.N * i.n) :=
  radixBinaryTime (M := N) (Small.base.mono fun _ ↦ Nat.le_add_right ..)
    (Small.base.mono fun _ ↦ Nat.le_add_left ..)

theorem act {E : Env BinaryPrice} (h : Act E input) :
    Act E (fun i ↦ .integerVector i.output) := by
  have hw : Act E (fun i ↦ .fractions i.w) := h.fst
  apply hw.fst.len.byZero
  · exact actCongr (actOn hw.fst (fun i ↦ n i = 0)) fun i ↦ by simp [output,i.property]
  have g := actOn h (fun i ↦ ¬ n i = 0)
  have hw' := actOn hw (fun i ↦ ¬ n i = 0)
  have hp (i : {i : BinaryPrice // ¬ n i = 0}) : 0 < i.val.n := Nat.pos_of_ne_zero i.property
  apply mapAct (seedOfFractions hw' hp) g
  intro D hD
  exact (roundBinaryCode (clearProgram (v := fun i ↦ i.val.w) hD.fst)
    (M := fun i ↦ i.val.N) hD.snd hp (fun i ↦ i.val.pos)).congr fun i ↦ by
      simp [output,i.property]

theorem spec (i : BinaryPrice) :
    (∀ j, (i.output j).natAbs < 2 ^ (Lattice.radixWidth i.n i.N * i.n)) ∧
    SameSigns i.w.val i.output i.N := by
  obtain ⟨n,w,N,pos⟩ := i
  cases n with
  | zero =>
    constructor
    · exact fun j ↦ Fin.elim0 j
    intro z _
    simp [dotProduct]
  | succ n =>
    obtain ⟨hb,hp⟩ := rounded_spec (clearVec w) (Nat.succ_pos _) pos
    exact ⟨hb,rational_signs w hp⟩

end BinaryPrice

/-- A single program handles every rational row and every positive cutoff.
Input N is an explicit bit string. Time and the number of bits of each
output coefficient are polynomial in n + N.size. Register width also
charges the rational input length. -/
theorem timedBinaryCompression :
    ∃ (q : ICode) (d e f : ℕ), ∀ {n : ℕ} (w : Fractions n) (N : ℕ), 1 ≤ N →
      Runs q d e (n + N.size) (.pair (.fractions w) (bits N.bits)) fun out ↦
        ∃ u : Fin n → ℤ, out = .integerVector u ∧
          (∀ j, (u j).natAbs < 2 ^ ((n + N.size + 2)^f)) ∧ SameSigns w.val u N := by
  obtain ⟨f,hf⟩ := BinaryPrice.widthTime
  let D := make BinaryPrice.size BinaryPrice.input BinaryPrice.inputTime
  have h : Act D BinaryPrice.input := Act.arg _ rfl
  let accept := fun i : BinaryPrice ↦ fun out ↦
    ∃ u : Fin i.n → ℤ, out = Value.integerVector u ∧
      (∀ j, (u j).natAbs < 2 ^ ((i.size + 2)^f)) ∧ SameSigns i.w.val u i.N
  have ok (i : BinaryPrice) : accept i (.integerVector i.output) := by
    obtain ⟨hu,hs⟩ := i.spec
    refine ⟨_,rfl,fun j ↦ (hu j).trans_le (Nat.pow_le_pow_right (by decide) ?_),hs⟩
    simpa using hf i 0 trivial
  obtain ⟨q,d,e,run⟩ := Act.finish (N := BinaryPrice.size) (src := BinaryPrice.input)
    (h := BinaryPrice.inputTime) (accept := accept) (BinaryPrice.act h) ok
  exact ⟨q,d,e,f,fun {n} w N hN ↦ run ⟨n,w,N,hN⟩⟩

end GroupOptimization.TrimodularIP.PriceReduction
