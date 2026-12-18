import GroupOptimization.Tape.Read

/-!
# A fixed transition on finite tape windows
-/

namespace GroupOptimization.GroupSFM.Machine

open Turing

namespace Tape

/-- Translation from the new local origin to the old local origin. -/
def shift : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

def old {r : ℕ} (d : SignType) (j : Fin (2*r+1)) : Fin (2*(r+1)+1) :=
  ⟨j.val + shift d, by cases d <;> simp only [shift] <;> omega⟩

theorem shift_id {r : ℕ} (d : SignType) (j : Fin (2*r+1)) (p : ℤ) :
    p + (d.cast : ℤ) + j.val - r = p + (old d j).val - ((r+1 : ℕ) : ℤ) := by
  cases d <;> simp only [old, shift, SignType.cast] <;> omega

def write (f : ℤ → Option Bool) (p : ℤ) (w : Option (Option Bool)) :=
  match w with
  | none => f
  | some a => Function.update f p a

end Tape

namespace Run

open Tape

variable {Ω : Type*} {E : Env Ω} {k q : ℕ} {r : Ω → ℕ}
  {x : Ω → List Bool} {c : ∀ u, State k q (x u)}

theorem workMove {f : Ω → ℤ → Option Bool} {p : Ω → ℤ}
    (hr : SP E (fun u ↦ .idx (r u)))
    (hf : SP E (fun u ↦ slot (r u+1) (f u) (p u)))
    (w : Option (Option Bool)) (d : SignType) :
    SP E (fun u ↦ slot (r u) (write (f u) (p u) w) (p u + d)) := by
  refine (((const E 2).mul hr).add (one E)).vec fun D l hi ↦ ?_
  have hj := hi.add (const D (shift d))
  have h := (hf.pull l).get (i := fun j ↦ old d j.2) hj
  cases w with
  | none => exact h.congr fun j ↦ by rw [shift_id]; rfl
  | some a =>
    have ht := hj.eq ((hr.pull l).add (one D))
    refine (ht.ite (const D (symbol a)) h).congr fun j ↦ ?_
    rw [shift_id, GroupOptimization.GroupSFM.Machine.Tape.write, Function.update_apply]
    have hh : p j.1 + (old d j.2).val - ((r j.1 + 1 : ℕ) : ℤ) = p j.1 ↔
        j.2.val + shift d = r j.1 + 1 := by simp only [old]; omega
    simp only [hh]
    split <;> rfl

theorem inputMove (hx : SP E (fun u ↦ .list .bit (x u)))
    (hi : SP E (fun u ↦ .idx (c u).inputPos.val)) (d : SignType) :
    SP E (fun u ↦ .idx (moveInputPos (c u).inputPos d).val) := by
  cases d with
  | zero => exact hi.congr fun _ ↦ by simp
  | neg =>
    refine (hi.sub (one E)).congr fun u ↦ ?_
    have h := val_moveInputPos_eq (c u).inputPos .neg
    simp only [SignType.cast] at h
    congr 1
    omega
  | pos =>
    have h := hi.lt (hx.len.add (one E))
    refine (h.ite (hi.add (one E)) hi).congr fun u ↦ ?_
    have hm := val_moveInputPos_eq (c u).inputPos .pos
    simp only [SignType.cast] at hm
    split <;> congr 1 <;> omega

theorem applyAction (hx : SP E (fun u ↦ .list .bit (x u)))
    (hr : SP E (fun u ↦ .idx (r u))) (hc : SP E (fun u ↦ view (r u+1) (c u)))
    (a : Action k Bool (Fin q)) :
    SP E (fun u ↦ view (r u) (a.apply (c u))) := by
  have hi := inputMove (c := c) hx hc.fst.snd a.inputTape
  have ho := hc.snd.snd.append (fixedBits E a.output.toList)
  refine ((const E (label a.state)).both hi).both (Run.both (fixedVector ?_) ho)
  intro i
  refine (workMove hr (hc.snd.fst.get (i := fun _ ↦ i) (const E i.val))
    (a.workTapes i).1 (a.workTapes i).2).congr fun u ↦ ?_
  cases h : (a.workTapes i).1 <;> simp [Action.apply, h, GroupOptimization.GroupSFM.Machine.Tape.write]

end Run
end GroupOptimization.GroupSFM.Machine
