import GeneralDeltaIP.AstraHost.Draw
import GeneralDeltaIP.AstraHost.Iteration
import GeneralDeltaIP.AstraHost.DeployCode

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Putting the local routines together -/

variable {m v : ℕ}

namespace Initial

variable (i : Initial)

def start : Round i.m := ⟨i.B.start i.large,i.B.start_valid i.large⟩

def last := i.start.iter i.start.C.d

def stop : Final := ⟨i.m,i.last.C.toBoard,i.start.reached⟩

def graph : Network i.last.C.toBoard := (solve i.stop).leg.draw

theorem network : i.graph.Valid := (solve i.stop).leg.valid

def family := deploy i.B.D i.last.C i.graph

theorem valid : i.family.Valid i.B := by
  exact i.last.valid.valid i.network (i.start.bound i.start.C.d).2.2.2.1

theorem transfers : i.family.Transfers i.B := by
  refine i.network.transfers fun x ξ a ↦ ?_
  exact (i.start.retained i.start.C.d x ξ).trans (i.B.first_rel i.large x ξ a)

end Initial

namespace Code

variable {Ω : Type} {E : Env Ω} {i : Ω → Initial}

theorem large (h : SP E (fun u ↦ (i u).B.code)) :
    SP E (fun u ↦ (i u).family.code) := by
  have first : SP E (fun u ↦ (i u).start.C.code) :=
    start (B := fun u ↦ (i u).B) h (fun u ↦ (i u).large)
  have last : SP E (fun u ↦ (i u).last.C.code) := iterate (r := fun u ↦ (i u).start) first
  have a : SP E (fun u ↦ (i u).graph.code) := draw (f := fun u ↦ (i u).stop) last.fst
  exact deployed (D := fun u ↦ (i u).B.D) (C := fun u ↦ (i u).last.C)
    (N := fun u ↦ (i u).graph) h.snd.snd.snd.snd last a

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
