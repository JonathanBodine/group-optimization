import TrimodularIP.Compression.Table

/-!
# Bit program transitions in the costed model
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



abbrev Instruction (p : BitProgram) := BitInstruction (Fin p.states) (Fin p.stackCount)

/-- One tick of the fixed bit program, including the exact packet
transmitted by an oracle request. -/
def act (p : BitProgram) (o : Word → Word) (c : p.Config) : Instruction p → p.Config
  | .jump q => {c with pc := some q}
  | .push s b q =>
    {c with pc := some q, store := Function.update c.store s (b :: c.store s)}
  | .pop s q =>
    {c with pc := some q, store := Function.update c.store s (c.store s).tail}
  | .emit b q => {c with pc := some q, bufferRev := b :: c.bufferRev}
  | .ask q =>
    let packet := c.bufferRev.reverse
    let answer := o packet
    {pc := some q, store := Function.update c.store p.answerStack answer, bufferRev := [],
     transcript := (packet,answer) :: c.transcript}
  | .halt => {c with pc := none}

def execute (p : BitProgram) (o : Word → Word) (c : p.Config) :
    Option (Fin p.states) → p.Config
  | none => c
  | some q => act p o c (p.instruction q (c.store (p.scan q)).head?)

def advance (p : BitProgram) (o : Word → Word) (c : p.Config) := execute p o c c.pc

variable {p : BitProgram} {o : Word → Word} {c d : p.Config} {k : ℕ}

theorem advance_tick (h : p.tick (fun _ ↦ o) c = some (k,d)) :
    1 ≤ k ∧ advance p o c = d := by
  cases hpc : c.pc with
  | none => simp [BitProgram.tick,hpc] at h
  | some q =>
    cases hi : p.instruction q (c.store (p.scan q)).head? <;>
      simp [BitProgram.tick,hpc,hi] at h <;>
      simp [advance,hpc,hi,execute,act,← h.2] <;> omega

variable {Ω : Type} {E : Env Ω} {f : Ω → Word → Word} {x : Ω → p.Config}

theorem instructionCode (h : SP E (fun i ↦ view p (x i)))
    (ho : ∀ w : Ω → Word, SP E (fun i ↦ bits (w i)) → SP E (fun i ↦ bits (f i (w i))))
    (q : Instruction p) :
    SP E (fun i ↦ view p (act p (f i) (x i) q)) := by
  have pc (s) := Run.const E (pcName p s)
  cases q with
  | jump q => exact (pc (some q)).both h.snd
  | halt => exact (pc none).both h.snd
  | push s b q =>
    have u := consCode (stackAt h s) (bitCode E b)
    exact (pc (some q)).both ((replaceStack h s u).both h.snd.snd)
  | pop s q =>
    exact (pc (some q)).both ((replaceStack h s (tailCode (stackAt h s))).both h.snd.snd)
  | emit b q =>
    exact (pc (some q)).both (h.snd.fst.both (consCode h.snd.snd (bitCode E b)))
  | ask q =>
    have u := ho _ (reverseCode h.snd.snd)
    exact (pc (some q)).both ((replaceStack h p.answerStack u).both (emptyCode E))

theorem advanceCode (h : SP E (fun i ↦ view p (x i)))
    (ho : ∀ w : Ω → Word, SP E (fun i ↦ bits (w i)) → SP E (fun i ↦ bits (f i (w i)))) :
    SP E (fun i ↦ view p (advance p (f i) (x i))) := by
  refine lookup (pcName p) (pc_inj p) (x := fun i ↦ (x i).pc) h.fst
    (fun q i ↦ view p (execute p (f i) (x i) q)) ?_
  rintro (_|q)
  · exact h
  exact lookup mark mark_inj (headCode (stackAt h (p.scan q)))
    (fun b i ↦ view p (act p (f i) (x i) (p.instruction q b)))
    (fun b ↦ instructionCode h ho _)

end GroupOptimization.TrimodularIP.PriceReduction
