import GeneralDeltaChallenges.PathGraphic
import GeneralDeltaIP.PathChart.Results
import GeneralDeltaIP.PathDecode.Results

/-! # Returning the endpoint arrays of a graph presenting the given binary space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

open BinaryCode Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

theorem basisSource (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Binary src (fun i ↦ SignTable.source (basis (A i))) := by
  have rows : Binary src (fun i ↦ matrix (basis (A i))) :=
    Binary.map arg.fst arg.snd fun _ h ↦ (basisCode h.fst h.snd).2.2
  exact arg.fst.pair (arg.snd.fst.pair rows)

private theorem unpack {r n : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {y : Value} (h : valid (basis A) y) :
    ∃ z, y = .pair (.bit (decide (IsGraphic (space A)))) z ∧
      (IsGraphic (space A) → ∃ (T : TreeEdges (keys A).card)
        (P : ColumnPairs (keys A).card n),
        space A = tension (ZMod 2) P.tail P.head ∧ z = encode T P) := by
  rcases h with ⟨bad,rfl⟩ | ⟨T,P,tree,eq,rfl⟩
  · have no : ¬ IsGraphic (space A) := mt (atBasis A).mp bad
    rw [decide_eq_false no]
    exact ⟨_,rfl,fun h ↦ (no h).elim⟩
  have yes := (atBasis A).mpr ⟨T,P,tree,eq⟩
  rw [decide_eq_true yes]
  refine ⟨_,rfl,fun _ ↦ ⟨T,P,?_,rfl⟩⟩
  rw [← pathSpace T P tree,Binary.rowSpace,eq]
  exact (basisResult A).1.symm

theorem graphicCode (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ graphicAnswer (A i)) := by
  obtain ⟨_,_,_,run⟩ := realize
  have dat := basisSource arg
  have nodes : Binary src (fun i ↦ .idx (keys (A i)).card) :=
    Binary.map arg.fst dat.snd.snd fun _ h ↦ h.len
  have dim := (indexBound nodes).add (indexBound arg.snd.fst)
  obtain ⟨y,hy,good⟩ := subroutine dat dim fun i ↦ run (basis (A i))
  choose z hz ok using fun i ↦ unpack (good i)
  have raw : Binary src (fun i ↦ .pair (.bit (decide (IsGraphic (space (A i))))) (z i)) :=
    (show Binary src y from hy).congr hz
  refine Procedure.branch (C := fun i ↦ IsGraphic (space (A i))) raw.fst ?_ ?_
  · choose T P span out using fun i : {i // IsGraphic (space (A i))} ↦ ok i.val i.property
    have child := (raw.snd.pull Subtype.val).congr out
    have size : Binary src (fun i ↦ .idx ((keys (A i)).card+1)) :=
      Binary.map arg.fst nodes fun F h ↦ h.add (Run.one F)
    have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
    exact ((yes.pull Subtype.val).pair ((size.pull Subtype.val).pair child.snd)).result
      fun i ↦ .inr ⟨_,_,span i,rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  exact ((no.pair no).pull Subtype.val).result fun i ↦ .inl ⟨i.property,rfl⟩

theorem graphic : Graphic := by
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (graphicCode (A := SignTable.Request.A) arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨t,v,h,s,time,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨t,_,h,s,time,bits,ok ⟨r,n,A⟩⟩

end GroupOptimization.GeneralDeltaIP.PathTest
