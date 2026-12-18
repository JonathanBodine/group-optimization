import GroupOptimization.Tape.Move

/-!
# Simulating a deterministic cslib step

A halted state idles. The finite view continues to shrink while the
machine configuration, including its output, is unchanged.
-/

namespace GroupOptimization.GroupSFM.Machine

open Turing

namespace Tape

variable {k q : ℕ} {x : List Bool}

noncomputable def action (M : MultiTapeTM k Bool (Fin q)) (a : Key k q) :
    Action k Bool (Fin q) :=
  match a.1 with
  | none => ⟨0, fun _ ↦ (none, 0), none, none⟩
  | some s => M.tr s a.2.1 a.2.2

theorem action_eq (M : MultiTapeTM k Bool (Fin q)) (c : State k q x) :
    (action M (key c)).apply c = M.step c := by
  cases h : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt h]
    apply Cfg.ext <;> simp [action, key, h, Action.apply]
  | some s =>
    rw [MultiTapeTM.step_of_state h]
    simp [action, key, h]

theorem output_le (M : MultiTapeTM k Bool (Fin q)) (c : State k q x) :
    (M.step c).output.length ≤ c.output.length + 1 := by
  rw [← action_eq, Action.apply_output, List.length_append]
  cases (action M (key c)).output <;> simp

end Tape

open Tape

namespace Run

variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {r : Ω → ℕ}
  {x : Ω → List Bool} {c : ∀ u, State k q (x u)}

theorem tapeStep (M : MultiTapeTM k Bool (Fin q))
    (hx : SP E (fun u ↦ .list .bit (x u))) (hr : SP E (fun u ↦ .idx (r u)))
    (hc : SP E (fun u ↦ view (r u+1) (c u))) :
    SP E (fun u ↦ view (r u) (M.step (c u))) := by
  refine (finiteBranch (body := fun a u ↦ view (r u) ((action M a).apply (c u)))
    (readKey hx (hr.add (one E)) hc)
    (fun a ↦ applyAction hx hr hc (action M a))).congr fun u ↦ ?_
  rw [action_eq]

theorem tapeStart (M : MultiTapeTM k Bool (Fin q)) (hr : SP E (fun u ↦ .idx (r u))) :
    SP E (fun u ↦ view (r u) (M.initCfg (x u))) := by
  have hv := (((const E 2).mul hr).add (one E)).vec (x := fun _ _ ↦ .idx 0)
    (fun D _ _ ↦ zero D)
  have ht := fixedVector (n := k) (v := fun u _ ↦ .vec (2*r u+1) fun _ ↦ .idx 0)
    fun _ ↦ hv
  have hi := (const E (label (some M.q₀))).both (one E)
  refine (hi.both (ht.both (nil E (fun _ ↦ Value.bit)))).congr fun u ↦ ?_
  simp [view, MultiTapeNTM.initCfg, Cfg.init, slot, symbol]

end Run
end GroupOptimization.GroupSFM.Machine
