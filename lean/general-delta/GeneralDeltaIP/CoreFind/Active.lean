import GeneralDeltaIP.CoreNear.Results
import GeneralDeltaIP.CoreScreen.Results
import GeneralDeltaIP.CoreScan.Results

/-! # Computing a suitable signed matrix from the actual input -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open Finset Matrix Module Cap
open scoped Classical

open GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine TrimodularIP.Program

variable {Ω : Type} {E : Env Ω} {I : Ω → Instance} {D k : ℕ}

theorem chooseAct {x : Ω → Value} {P : Ω → Value → Prop}
    (seed : Act E (fun _ ↦ Seed.seed true)) (h : Act E x)
    (body : ∀ F : Env Ω, SP F x → ∃ y, SP F y ∧ ∀ i, P i (y i)) : Computes E P := by
  obtain ⟨_,hx⟩ := h
  let F : Env Ω := ⟨fun _ ↦ silent,E.N,x,E.pre,hx.out.1,hx.out.2⟩
  obtain ⟨y,hy,ok⟩ := body F (Run.arg _)
  obtain ⟨_,run⟩ := Seed.Integral.simulated (hy.integer (fun _ ↦ rfl))
  obtain ⟨_,hu⟩ := seed
  exact ⟨y,⟨_,(hu.pair hx).comp run⟩,ok⟩

def target (D k : ℕ) (I : Instance) := nearMatrix D (Nat.log 2 D + 2*k) I.m I.kernel

theorem active (arg : Act E (fun i ↦ (I i).input)) (promised : ∀ i, (I i).Promised D)
    (few : ∀ i, (exceptions (I i).A).card ≤ k) (pos : ∀ i, 0 < (I i).n) :
    Computes E (fun i ↦ target D k (I i)) := by
  have seed := Program.seedOfFull (I := I) arg (fun i ↦ (promised i).1) pos
  refine chooseAct seed arg fun F input ↦ ?_
  obtain ⟨good,aux⟩ := screenCode (A := fun i ↦ (I i).A) input.snd.snd.len input.fst
  obtain ⟨p,s,selected,code⟩ := scanCode input.snd.snd.len good aux
  refine ⟨_,code,fun i ↦ ?_⟩
  obtain ⟨Y,ok,dist⟩ := near (I i) (promised i) (s i) (selected i)
  exact ⟨Y,ok,dist.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (few i)) _)⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
