import GeneralDeltaIP.Paper2.PriceFaces

/-! # Producing the explicit query without inspecting the input price length -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Prices

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {n B : ℕ}

open TrimodularIP.PriceReduction OAI.Optimization.LinearProgramming.Lattice
open Certificates

theorem pow_bits (k : ℕ) : (2^k : ℕ).bits = List.replicate k false ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, mul_comm, show 2 * 2^k = Nat.bit false (2^k) by simp,
      Nat.bits_append_bit _ _ (by simp),
      ih,List.replicate_succ,List.cons_append]

theorem power_code {Ω : Type} {E : Env Ω} {k : Ω → ℕ}
    (a : SP E (fun i ↦ .idx (k i))) :
    SP E (fun i ↦ bits (2^(k i) : ℕ).bits) := by
  have z : SP E (fun i ↦ bits (List.replicate (k i) false)) := by
    have h : SP E (fun i ↦ .idx (List.replicate (k i) false).length) :=
      a.congr fun i ↦ by simp
    exact h.vec fun D _ _ ↦ (Run.no D).congr fun i ↦ by simp
  exact (z.append (constantCode E [true])).congr fun i ↦ by rw [pow_bits]

structure Task where
  n : ℕ
  B : ℕ
  hn : 1 ≤ n
  hb : 1 ≤ B
  c : Fractions n

namespace Task
def size (i : Task) := i.n + i.B.size
def src (i : Task) := input i.c i.B
def u (i : Task) := rounded (clearVec i.c) (cutoff i.n i.B)

theorem words : Time size (fun i ↦ i.src.words) := by
  obtain ⟨f,h⟩ := BinaryPrice.inputTime
  exact ⟨f,fun i ↦ h ⟨i.n,i.c,i.B,i.hb⟩⟩

theorem pos (i : Task) : 0 < cutoff i.n i.B := by unfold cutoff; positivity

def env := make size src words

theorem program : SP env (fun i ↦ bits (word i.u)) := by
  have h : SP env src := Run.arg _
  have a : SP env (fun i ↦ .fractions i.c) := h.fst
  have z : SP env (fun i ↦ .idx i.B.size) :=
    h.snd.len.congr fun i ↦ by rw [Nat.size_eq_bits_len]
  have w := clearProgram (v := c) a
  have b := power_code (a.fst.len.add z)
  exact simulate (allowanceBinaryCode w.len b) (inputBinaryCode w.len b)
    (fun i ↦ askSize (clearVec i.c)) (service w)
    (fun i ↦ completes (clearVec i.c) i.hn i.pos)

theorem width : Time size (fun i ↦ (word i.u).length) :=
  program.len.words.mono fun _ ↦ Nat.le_succ _

theorem correct (i : Task) (S : Set (Fin i.n → ℝ)) (a : directions S i.B ∨ binary S) :
    face S i.c.val = face S (intVec ℚ i.u) ∧
      ∀ opt, optimizer S opt → (fun j ↦ ((opt (word i.u)).val j : ℝ)) ∈ face S i.c.val := by
  have hs := TrimodularIP.Short.rational_signs i.c (rounded_spec (clearVec i.c) i.hn i.pos).2
  have eq := same (a.elim id (fun h ↦ binary_directions h i.hb)) hs
  exact ⟨eq,fun _ opt ↦ eq.symm ▸ opt i.u⟩

end Task

theorem shortPrices : ShortPrices := by
  obtain ⟨f,hf⟩ := Task.width
  obtain ⟨q,d,e,hq⟩ := compile Task.program (P := fun i out ↦ out = bits (word i.u)) (fun _ ↦ rfl)
  refine ⟨q,d,e,f,?_⟩
  intro n B hn hb c
  let i : Task := ⟨n,B,hn,hb,c⟩
  obtain ⟨t,y,r,z,time,store,rfl⟩ := hq i
  exact ⟨t,_,r,z,time,store,i.u,rfl,by simpa [Task.size,i] using hf i 0 trivial,Task.correct i⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Prices
