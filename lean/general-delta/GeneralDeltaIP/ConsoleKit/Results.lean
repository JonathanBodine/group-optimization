import GeneralDeltaIP.ConsoleProgram.Results
import GeneralDeltaIP.ConsoleSites.Results
import GeneralDeltaIP.SignalCopy.Results

/-! # Assembling the wiring operations of a console -/

namespace GroupOptimization.GeneralDeltaIP.Console

open Timed Signal

variable {R C S T : Type} [Fintype R] [Fintype T]
    {P : Data R C S T} {o : Offset R T} {f g : Rule R T}

theorem weaken (h : performs P o f) (imp : ∀ x z a b, f x z a b → g x z a b) :
    performs P o g := by
  obtain ⟨cmd, act, step⟩ := h
  exact ⟨cmd, act, fun x z a ↦ imp x z a _ (step x z a)⟩

theorem seq (h : performs P o f) (k : performs P o g) :
    performs P o (Signal.composite f g) := by
  obtain ⟨first, exec, step⟩ := h
  obtain ⟨second, run, next⟩ := k
  exact ⟨thenDo first second, chain P o _ _ exec run,
    fun x z a ↦ ⟨_, step x z a, next x z (first x z a)⟩⟩

theorem makeKit : MakeKit := by
  intro n E C S T _ _ P o linked
  refine ⟨⟨moves P o, allows P o, ?_, ?_, ?_, Console.copy P o linked, direct P o,
    mirror P o, pull P o, guardSites P o linked⟩, rfl, rfl⟩
  · exact ⟨fun _ _ a ↦ a, Signal.identity P o, fun _ _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  · intro f g hf imp
    exact weaken hf (fun _ _ _ _ h ↦ ⟨h.1, fun zero ↦ imp _ _ (h.2 zero)⟩)
  · intro f g hf hg
    apply weaken (seq hf hg)
    rintro _ _ _ _ ⟨c, eq, h⟩
    exact ⟨h.1.trans eq.1, fun zero ↦ ⟨sites c, eq.2 zero, h.2 (eq.1.trans zero)⟩⟩

end GroupOptimization.GeneralDeltaIP.Console
