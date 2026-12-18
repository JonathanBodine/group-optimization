import GroupOptimization.Minimization.BatchProgram
import GroupOptimization.Minimization.Solver

/-!
# The program for a complete iteration

At each update the postcondition extends a bound on a common denominator
using precisely the greedy coordinates read by the support reduction. The
algorithm sees neither the allowance B nor any of these proof witnesses.
-/

namespace GroupOptimization.GroupSFM.Machine

open Schrijver SchrijverSFM
open scoped Classical

universe w

variable {Ω : Type w} {E : Env Ω} {n : Ω → ℕ} {R L : Ω → ℕ → ℕ}
variable {P : ∀ u, State (n u)} {f : ∀ u, ValueFunction (n u)}
variable {p : ∀ u, Triple (n u)}

theorem Run.inherited {x : Ω → Value} {Q : Ω → ℕ → Prop}
    (h : SP E x) (hq : ∀ u B, E.pre u B → Q u B) : Run E x Q := by
  obtain ⟨p, a, he, ha, _⟩ := h
  exact ⟨p, a, he, ha, fun u B t ↦ hq u B t.1⟩

namespace Evaluates

private theorem update (ev : Evaluates E f R) (hn : SP E (fun u ↦ .idx (n u)))
    (hp : SP E (fun u ↦ .pack (P u))) (ht : SP E (fun u ↦ .triple (p u)))
    (ha : SP E (fun u ↦ .mat ((P u).table (f u))))
    (hx : SP E (fun u ↦ .rats (point (f u) (P u).mix)))
    (hf : ∀ u, Submodular (f u)) (hv : ∀ u, (P u).Valid)
    (htest : ∀ u, Test (P u) (f u) (p u).s (p u).t (p u).i)
    (hL : ∀ u B, E.pre u B → (P u).Fits (L u B)) :
    Run E (fun u ↦ .pack (((P u).raw (hf u) (p u)).compress (f u)))
      (fun u B ↦ (((P u).raw (hf u) (p u)).compress (f u)).Fits
        (L u B + increase (n u) (greedySize (R u B)))) := by
  refine (ev.raw hp ht ha hx hf htest).share fun D l hr _ ↦ ?_
  refine ((ev.pull l).greedyTable hr).assign fun F r htab hwidth ↦ ?_
  have h := (hn.pull (r.trans l)).compress (hr.pull r) htab
    (fun u ↦ Pack.raw_nonneg (hf u) (hv u) (htest u))
  refine h.inherited fun u B t ↦ ?_
  exact (hL _ _ ((r.trans l).pre u B t)).iterate (hf u) (hv u) (htest u) (hwidth u B t)

theorem advance (ev : Evaluates E f R) (hn : SP E (fun u ↦ .idx (n u)))
    (hp : SP E (fun u ↦ .pack (P u))) (hf : ∀ u, Submodular (f u))
    (hv : ∀ u, (P u).Valid) (hL : ∀ u B, E.pre u B → (P u).Fits (L u B)) :
    Run E (fun u ↦ .pack (Schrijver.advance (hf u) (hv u)))
      (fun u B ↦ (Schrijver.advance (hf u) (hv u)).Fits
        (L u B + increase (n u) (greedySize (R u B)))) := by
  refine (ev.greedyTable hp).share fun D l ha _ ↦ ?_
  have hx := (hn.pull l).point (hp.pull l) ha
  have htest : SP D (fun u ↦ .bit (decide (Terminal (f u) (P u).mix))) :=
    (hp.pull l).terminal hv hx
  refine htest.branchOn ?_ ?_
  · intro F r
    have h := r.trans l
    refine ((hp.pull h).congr ?_).inherited fun u B t ↦ ?_
    · intro u; rw [Schrijver.advance, dite_eq_left u.2]; rfl
    · rw [Schrijver.advance, dite_eq_left u.2]
      exact (hL _ _ (h.pre u B t)).mono (Nat.le_add_right ..)
  · intro F r
    have h := r.trans l
    have ht := (hp.pull h).pivot (fun u ↦ hv u.1) (hx.pull r) fun u ↦ u.2
    refine ht.share fun J k hq _ ↦ ?_
    have z := k.trans h
    have hw := (ev.pull z).update (hn.pull z) (hp.pull z) hq (ha.pull (k.trans r))
      (hx.pull (k.trans r)) (fun u ↦ hf u.1) (fun u ↦ hv u.1)
      (fun u ↦ triple_spec (pivot_exists (hv u.1) u.2))
      (L := fun u ↦ L u.1) (fun u B t ↦ hL _ _ (z.pre u B t))
    refine (hw.congr ?_).weaken ?_
    · intro u; rw [Schrijver.advance, dite_eq_right u.2]; rfl
    · intro u B hu; rw [Schrijver.advance, dite_eq_right u.2]; exact hu

end Evaluates

end GroupOptimization.GroupSFM.Machine
