import GeneralDeltaIP.AstraHost.Recognize
import GeneralDeltaIP.AstraHost.PinCode

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Computing the final network -/

namespace Code

variable {Ω : Type} {E : Env Ω} {f : Ω → Final}

theorem path (h : SP E (fun u ↦ (f u).B.code)) :
    SP E (fun u ↦ (solve (f u)).leg.code) := by
  obtain ⟨a,b⟩ := arrays h
  have hv := h.snd.fst.len.add (Run.one E)
  have U := incidence hv a
  have x := indices (x := fun u ↦ (solve (f u)).P.tail) hv b.snd.fst
  have y := indices (x := fun u ↦ (solve (f u)).P.head) hv b.snd.snd
  exact y.both (x.both U)

theorem draw (h : SP E (fun u ↦ (f u).B.code)) :
    SP E (fun u ↦ (solve (f u)).leg.draw.code) := by
  have a := oriented (path h) h
  have p := pins (fun u ↦ (solve (f u)).leg.spec) a h
  exact a.fst.both (a.snd.fst.both (a.snd.snd.both p))

end Code

theorem draw : Draw := by
  have a : Binary Final.src Final.src := Act.arg _ rfl
  have b : Binary Final.src (fun i ↦ (solve i).leg.draw.code) :=
    Binary.map a.fst a.snd fun _ h ↦ Code.draw (f := id) h
  exact bitRun_iff.mpr (Procedure.iff_binary.mpr ⟨_,b,fun i ↦ ⟨_,(solve i).leg.valid,rfl⟩⟩)

end GroupOptimization.GeneralDeltaIP.Astra.Host
