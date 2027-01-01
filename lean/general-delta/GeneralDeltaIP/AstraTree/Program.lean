import GeneralDeltaIP.AstraTree.Initial
import GeneralDeltaIP.AstraTree.Storage

/-! # The bounded dynamic program, with B used only in the time proof -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Binary GroupConstrainedIP.Certificates TrimodularIP.Program Finset

variable {Ω : Type*} {E : Env Ω} {U : Ω → Box} {P : ∀ i, Plan (U i).N}
  {s : ∀ i, (P i).State (J := U i)} {j : ∀ i, (P i).Slot}
  {D k g : ℕ} {W B r : Ω → ℕ}

/-- As in TrimodularIP.Program.computeAct, retaining the equality
of complexity parameters for the proof of the storage bound. -/
theorem runBound {x y : Ω → Value} (unit : Act E (fun _ ↦ Seed.seed true)) (h : Act E x)
    (body : ∀ F : Env Ω, F.N = E.N → (∀ i, F.oracle i = silent) → SP F x → SP F y) : Act E y := by
  obtain ⟨_,hx⟩ := h
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,hx.out.1,hx.out.2⟩
  obtain ⟨_,run⟩ := Seed.Integral.simulated
    ((body F rfl (fun _ ↦ rfl) (Run.arg _)).integer (fun _ ↦ rfl))
  obtain ⟨_,hu⟩ := unit
  exact ⟨_,(hu.pair hx).comp run⟩

theorem execute (pos : 1 ≤ D) (gpos : 1 ≤ g) (a : Act E (fun i ↦ (U i).src))
    (h : Act E (fun i ↦ (P i).code)) (w : Act E (fun i ↦ .idx (W i)))
    (v : ∀ i, (P i).Valid (J := U i) D k g (W i) (B i)) (bill : Time E.N B) :
    Computes E fun i z ↦ ∃ y, z = answer (J := U i) y ∧ (U i).Solved y := by
  obtain ⟨s,b,u⟩ := initial (U := U) (P := P) gpos a h w v pos
  let R := fun i ↦ (s i).state (P i).t
  have inv (i) : (R i).Inv D k g (W i) (B i) (P i).t := State.always (v i) (u i) _
  have done (i) := State.done (v i) (inv i)
  let slot := fun i ↦ Machine.pick (done i)
  let T := fun i ↦ (R i).table (slot i)
  have good (i) : (U i).Good univ (T i) := by
    have f := Machine.pick_spec (done i)
    exact f.2 ▸ (inv i).good (slot i) f.1
  refine ⟨fun i ↦ answer (J := U i) (read (T i)),?_,fun i ↦ ⟨_,rfl,read_ok (good i)⟩⟩
  refine runBound a.fst.fst (a.pair (h.pair b)) fun V size quiet t ↦ ?_
  have run := loop (U := U) (P := P) (s := s) quiet t.snd.fst t.fst t.snd.snd v u
    (size.symm ▸ indexBound w) (size.symm ▸ bill)
  exact readCode (U := U) (T := T) t.fst.fst (getCode (U := U) (P := P) (s := R) t.snd.fst run done)

end GroupOptimization.GeneralDeltaIP.Astra.Shore.Box.Plan
