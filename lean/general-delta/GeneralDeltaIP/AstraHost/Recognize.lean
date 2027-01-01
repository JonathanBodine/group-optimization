import GeneralDeltaIP.AstraHost.Network
import GeneralDeltaIP.AstraHost.Graphic
import GroupOptimization.GroupConstrainedIP.SignedDecomposition

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Calling the signed path recognizer -/

open private TableauTests.recognizer_exists TableauTests.public_answer
  from GroupOptimization.TU.RankWitness
open private GroupConstrainedIP.signedDecomposition_aux_arrays
  GroupConstrainedIP.signedDecomposition_aux_ternary from GroupOptimization.GroupConstrainedIP.SignedDecomposition

def solver := TableauTests.recognizer_exists.choose

structure Solution (i : Final) where
  T : Digraph (i.B.d+1) i.B.d
  P : Digraph (i.B.d+1) i.B.n
  tree : T.Tree
  path : pathMatrix T P = i.B.H
  run : solver.Run i.B.H ([true],TreePaths.endpoints T P)

def Solution.leg {i : Final} (s : Solution i) : Leg i.B := Leg.of_path s.tree s.path

theorem recognized (i : Final) : Nonempty (Solution i) := by
  have h : solver.Spec := TableauTests.recognizer_exists.choose_spec
  obtain ⟨out,r⟩ := (h.2.2.2 _ _ i.B.H
    (GroupConstrainedIP.signedDecomposition_aux_ternary i.B.tu)).2
  rcases TableauTests.public_answer r with ⟨T,P,t,p,rfl⟩|⟨_,bad⟩
  · exact ⟨T,P,t,p,r⟩
  exact (bad (i.B.realizable i.none)).elim

def solve (i : Final) := Classical.choice (recognized i)

theorem run_bit {i : Final} (s : Solution i) :
    solver.binary.returns (TreePaths.inputBits i.B.H)
      (TreePaths.outputBits ([true],TreePaths.endpoints s.T s.P))
      (solver.C * (1+i.B.d+i.B.n)^solver.d) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := s.run
  exact e

theorem integers {i : Final} (s : Solution i) :
    (Tape.integers (TreePaths.outputBits ([true],TreePaths.endpoints s.T s.P))).map Int.cast =
      TreePaths.endpoints s.T s.P := by
  rw [Tape.integers_output,List.map_map]
  simp [TreePaths.endpoints,IntegerTape.idArray,Function.comp_def]

namespace Code

variable {Ω : Type} {E : Env Ω} {f : Ω → Final}

theorem arrays (h : SP E (fun u ↦ (f u).B.code)) :
    SP E (fun u ↦ .signedGraph (solve (f u)).T) ∧
    SP E (fun u ↦ .signedGraph (solve (f u)).P) := by
  have a : SP E (fun u ↦ .integerMatrix (f u).B.H) := h.snd.fst
  have w := Run.matrixWord h.fst a
    (fun u ↦ GroupConstrainedIP.signedDecomposition_aux_ternary (f u).B.tu)
  have b := (Run.const E solver.C).mul ((((Run.one E).add a.len).add h.fst).powIndex solver.d)
  have out := Run.bitMachineReturns solver.binary w b (fun u ↦ run_bit (solve (f u)))
  have data : SP E (fun u ↦ .list .rat (TreePaths.endpoints (solve (f u)).T (solve (f u)).P)) :=
    out.outputIntegers.congr fun u ↦ by
      conv_rhs => rw [← integers (solve (f u)),Value.list_map]
  exact GroupConstrainedIP.signedDecomposition_aux_arrays a.len h.fst data

theorem indices {n v : Ω → ℕ} {x : ∀ u, Fin (n u) → Fin (v u)}
    (hv : SP E (fun u ↦ .idx (v u))) (hx : SP E (fun u ↦ .slotIDs (fun i ↦ (x u i).val))) :
    SP E (fun u ↦ numbers (x u)) := by
  refine hx.len.vec fun _ l i ↦ ?_
  let R (t : Steps n) (j : Fin (v t.1)) := j = x t.1 t.2
  have e (t : Steps n) : ∃ j, R t j := ⟨_,rfl⟩
  refine ((hv.pull l).selectIndex (R := R) e ?_).congr fun t ↦ ?_
  · intro _ k j
    exact (j.castQ.eqQ (((hx.pull l).entry i).pull k)).iff fun _ ↦ by simp [R,Fin.ext_iff]
  exact congrArg (fun a : Fin (v t.1) ↦ Value.idx a.val) (Machine.pick_spec (e t))

theorem incidence {n v : Ω → ℕ} {G : ∀ u, Digraph (v u) (n u)}
    (hv : SP E (fun u ↦ .idx (v u))) (hg : SP E (fun u ↦ .signedGraph (G u))) :
    SP E (fun u ↦ .mat (overQ (G u).incidence)) := by
  have a := indices (x := fun u ↦ (G u).tail) hv hg.snd.fst
  have b := indices (x := fun u ↦ (G u).head) hv hg.snd.snd
  have r := hv.representingSeparation_aux_identityZ
  refine (minus (r.representingSeparation_aux_columnsZ b)
    (r.representingSeparation_aux_columnsZ a) a.len).congr fun u ↦ ?_
  have e : place (G u).head - place (G u).tail = (G u).incidence := by
    ext i j
    simp [place,Digraph.incidence,Matrix.one_apply,eq_comm]
  rw [← e]
  rfl

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
