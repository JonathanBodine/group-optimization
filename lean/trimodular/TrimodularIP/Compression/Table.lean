import TrimodularIP.Compression.Words

/-!
# Compiling finite transition tables and bit stacks
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω}

/-- Compile a finite transition table once, for all inputs. -/
theorem lookup {α : Type} [Fintype α] (e : α → ℕ) (he : Function.Injective e)
    {x : Ω → α} (hx : SP E (fun i ↦ .idx (e (x i))))
    (f : α → Ω → Value) (hf : ∀ a, SP E (f a)) :
    SP E (fun i ↦ f (x i) i) := by
  suffices ∀ S : Finset α, SP E (fun i ↦ if x i ∈ S then f (x i) i else .idx 0) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using Run.zero E
  | @insert a S ha ih =>
    refine ((hx.eq (Run.const E (e a))).ite (hf a) ih).congr fun i ↦ ?_
    by_cases h : x i = a
    · simp [h]
    simp [he.eq_iff,h]

abbrev pcName (p : BitProgram) (q : Option (Fin p.states)) :=
  (Fintype.equivFin _ q).val

abbrev bank (p : BitProgram) (v : Fin p.stackCount → Word) :=
  Value.vec p.stackCount fun s ↦ bits (v s)

/-- Only the live state, stacks and partial output are represented.
A stateless oracle cannot observe the trace prefix. -/
def view (p : BitProgram) (c : p.Config) :=
  Value.pair (.idx (pcName p c.pc)) (.pair (bank p c.store) (bits c.bufferRev))

variable {p : BitProgram} {c : Ω → p.Config}

theorem pc_inj (p : BitProgram) : Function.Injective (pcName p) :=
  fun _ _ h ↦ (Fintype.equivFin _).injective (Fin.ext h)

theorem tableStacks {v : Ω → Fin p.stackCount → Word}
    (h : ∀ s, SP E (fun i ↦ bits (v i s))) :
    SP E (fun i ↦ bank p (v i)) := by
  refine (Run.const E p.stackCount).vec fun D l hi ↦ ?_
  exact lookup (E := D) (@Fin.val p.stackCount) Fin.val_injective (x := fun u ↦ u.2) hi
    (fun s i ↦ bits (v i.1 s)) (fun s ↦ (h s).pull l)

theorem stackAt (hc : SP E (fun i ↦ view p (c i))) (s : Fin p.stackCount) :
    SP E (fun i ↦ bits ((c i).store s)) :=
  hc.snd.fst.get (i := fun _ ↦ s) (Run.const E s.val)

theorem replaceStack (hc : SP E (fun i ↦ view p (c i))) (s : Fin p.stackCount)
    {w : Ω → Word} (hw : SP E (fun i ↦ bits (w i))) :
    SP E (fun i ↦ bank p (Function.update (c i).store s (w i))) := by
  apply tableStacks
  intro t
  by_cases he : t = s
  · subst t; simpa using hw
  simpa [he] using stackAt hc t

theorem initialCode (p : BitProgram) {w : Ω → Word} (hw : SP E (fun i ↦ bits (w i))) :
    SP E (fun i ↦ view p (p.initial (w i))) := by
  suffices h : SP E (fun i ↦ bank p (p.initial (w i)).store) from
    (Run.const E (pcName p (some p.start))).both (h.both (emptyCode E))
  apply tableStacks
  intro s
  by_cases he : s = p.inputStack
  · simpa [BitProgram.initial,he] using hw
  simpa [BitProgram.initial,he] using emptyCode E

end GroupOptimization.TrimodularIP.PriceReduction
