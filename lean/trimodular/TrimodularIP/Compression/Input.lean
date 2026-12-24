import TrimodularIP.Compression.Digit
import TrimodularIP.Compression.Wire
import TrimodularIP.Compression.Simulation

/-!
# Physical input to the sign-preserving rounding machine
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

def digitView (s : ℕ × Word) := Value.pair (.idx s.1) (bits s.2)

theorem digitCode {s : Ω → ℕ × Word} (h : SP E (fun i ↦ digitView (s i))) :
    SP E (fun i ↦ digitView (digitStep (s i))) := by
  have hb := (lowCode h.fst).singleton (e := fun _ ↦ Value.bit)
    (a := fun i ↦ (s i).1.bodd)
  have hw := h.snd.append hb
  exact ((h.fst.eq (.zero E)).ite h ((halfCode h.fst).both hw)).congr fun i ↦ by
    unfold digitStep
    split <;> rfl

theorem digitStored (hn : Time E.N n) :
    Storage E n (fun i t ↦ digitView (digitState (n i) t)) (fun _ _ _ ↦ True) := by
  have a := hn.add (.const 1)
  have b := (hn.add hn).add (.const 1)
  constructor
  · refine (((a.add b).add (.const 1)).pull Sigma.fst).mono fun i ↦ ?_
    have h := digits (n i.1) i.2.val
    have hl := congrArg List.length h.1
    simp only [List.length_append,Nat.size_eq_bits_len] at hl
    have hn' := Nat.size_le_self (n i.1)
    have hw := words_bits (x := (digitState (n i.1) i.2.val).2)
      (b := n i.1) (by omega)
    simp only [digitView,Value.words]
    omega
  refine (Small.const 0).mono fun i ↦ ?_
  simp [digitView,bits,Value.list,Value.width]

theorem binaryCode (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ bits (n i).bits) := by
  have h := hn.fold (hn.both (emptyCode E)) (digitStored hn.idx_time)
    fun _ _ _ h ↦ digitCode h
  exact h.snd.congr fun i ↦ by rw [digit_done]

theorem onesFrame (k : ℕ) :
    frame (List.replicate k true) = List.replicate (k+k) true ++ [false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,show k+1+(k+1) = k+k+1+1 by omega,
      List.replicate_succ (n := k+k+1),List.replicate_succ (n := k+k)]
    simp [frame] at ih ⊢
    exact ih

theorem onesCode (hn : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ bits (List.replicate (n i) true)) := by
  have h : SP E (fun i ↦ .idx (List.replicate (n i) true).length) :=
    hn.congr fun i ↦ by simp
  exact h.vec fun D _ _ ↦ (Run.yes D).congr fun i ↦ by simp

theorem inputCode {m : Ω → ℕ} (hn : SP E (fun i ↦ .idx (n i)))
    (hm : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ bits (input (n i) (m i))) := by
  open OAI.ExactQuantumFactoring.BitStackProgram in
  exact (((onesCode (hn.add hn)).append (constantCode E [false])).append
    (binaryCode hm)).congr fun i ↦ by
      simp [input,Lattice.Bit.Driver.inputCode,prodCode,pairBits,quoteBits_eq_frame,
        unaryCode,onesFrame]

end GroupOptimization.TrimodularIP.PriceReduction
