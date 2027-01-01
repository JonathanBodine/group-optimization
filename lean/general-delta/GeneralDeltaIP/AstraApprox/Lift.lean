import GeneralDeltaIP.AstraApprox.Compare
import GeneralDeltaIP.TerminalReport.Results
import GeneralDeltaIP.ThreeRead.Results
import GeneralDeltaIP.AstraStars.Family

/-! # Theorem B. The lift on coefficient rows and its three-term relations. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open Replication PortMinor PortMap
open PortChart (Bin)
open Actual ThreeRead GroupConstrainedIP.Certificates TrimodularIP.Program
open PortLinks


variable {n r m b k g : ℕ} {L : Rational n} {V W : Space n} {S T : Shore.Family n}

def scale := Stars.familyLift.choose * (6+1)

theorem scale_pos : 0 < scale :=
  Nat.mul_pos Stars.familyLift.choose_spec.1 (by decide)

structure SignedSolution (L : Rational n) (A : Matrix (Fin n) (Fin m) ℤ) (q : ℕ) : Prop where
  simple : ∀ j, Gain.Reading.Simple (A j)
  root : Gain.Reading.grounded A
  exactAdd : respects L (readings ℚ A)
  near : distance L (readings ℚ A) ≤ q
  cap : Cap.rho (readings ℚ A) ≤ 2^q
  packing : Stable.Clause.Packing (Gain.Reading.physical A) q

def liftResult (L : Rational n) (g : ℕ) (y : Value) :=
  ∃ (p q : ℕ) (Y : Matrix (Fin n) (Fin p) ℤ),
    q ≤ scale * g ∧ SignedSolution L Y q ∧ y = .integerMatrix Yᵀ

theorem liftAt {Ω : Type} {E : Env Ω} {n r m g : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {a z : ∀ i, Fin (n i) → Fin (m i)}
    (mat : SP E (fun i ↦ .integerMatrix (H i)))
    (graph : SP E (fun i ↦ PathTest.graph (a i) (z i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (bound : ∀ i, Stars.beta (Cap.rowSpace (H i)) (a i) (z i) ≤ g i) :
    ∃ y, SP E y ∧ ∀ i, liftResult (Cap.rowSpace (H i)) (g i) (y i) := by
  obtain ⟨b,B,_,lst,ok⟩ := ThreeRead.compile (H := H) graph.snd.fst.len mat
  have good (i) : Actual.allowed 6 (H i) (a i) (z i) (B i) := by
    intro w hw
    rcases (ok i).2 hw with rfl|test
    · exact ⟨Submodule.zero_mem _,by simp [touches]⟩
    exact ThreeRead.small _ _ _ _ test
  have data : SP E (fun i ↦ problem (H i) (a i) (z i) (B i)) :=
    (graph.fst.both (mat.both graph.snd)).both lst
  obtain ⟨_,spec⟩ := Stars.familyLift.choose_spec
  obtain ⟨p,s,A,code,done⟩ := spec (H := H) (a := a) (z := z) (B := B)
    (d := fun _ ↦ 6) data full good
  refine ⟨_,code.snd,fun i ↦ ⟨p i,scale * Stars.beta (Cap.rowSpace (H i)) (a i) (z i),A i,
    Nat.mul_le_mul_left _ (bound i),?_,rfl⟩⟩
  have sol := (done i).2.2
  exact ⟨sol.simple,sol.root,(ThreeRead.detect _ _).mpr fun w hw ↦
    sol.exactRelations w ((ok i).1 hw),sol.near,sol.cap,sol.packing⟩

open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated

theorem liftCode {Ω : Type} {E : Env Ω} {n r m g : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    {a z : ∀ i, Fin (n i) → Fin (m i)}
    (mat : Act E (fun i ↦ RecoverRegular.capSource (H i)))
    (graph : Act E (fun i ↦ PathTest.graph (a i) (z i)))
    (bound : ∀ i, Stars.beta (Cap.rowSpace (H i)) (a i) (z i) ≤ g i) :
    Computes E (fun i ↦ liftResult (Cap.rowSpace (H i)) (g i)) := by
  refine Gain.Reading.Core.chooseAct mat.fst (mat.snd.snd.pair graph) fun D arg ↦ ?_
  have h : SP D (fun i ↦ .mat (overQ (H i))) := arg.fst
  have ids := h.greedyOrder h.len.empty (fun _ ↦ rfl)
  have rows : SP D (fun i ↦ .integerMatrix (independent (H i))) := h.pickRows ids
  have eq (i) := (sameRows (H i)).2
  obtain ⟨y,code,ok⟩ := liftAt (g := g) (H := fun i ↦ independent (H i)) (a := a) (z := z)
    rows arg.snd (fun i ↦ (sameRows (H i)).1) (by intro i; rw [eq]; exact bound i)
  exact ⟨y,code,fun i ↦ by rw [← eq]; exact ok i⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Hub
