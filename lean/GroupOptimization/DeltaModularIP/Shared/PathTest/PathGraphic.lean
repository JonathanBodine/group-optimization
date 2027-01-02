import GroupOptimization.DeltaModularIP.Shared.Gain.CoreFind
import GroupOptimization.DeltaModularIP.Shared.PathTest.PathBasis
import GroupOptimization.DeltaModularIP.Shared.SignTable.SignStages

/-! # Passing between binary paths and the computed signing -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open Matrix TreePaths Polyhedra

private theorem zero_iff {r n : ℕ} {B : Matrix (Fin r) (Fin n) ℤ}
    (tu : B.IsTotallyUnimodular) (i : Fin r) (j : Fin n) :
    B i j = 0 ↔ B.map (Int.castRingHom (ZMod 2)) i j = 0 := by
  obtain ⟨s,hs⟩ := tu.apply i j
  rw [Matrix.map_apply,← hs]
  cases s <;> decide

private theorem flip_unit (u : ℤˣ) : flipSign (decide ((u : ℤ) = -1)) = u := by
  rcases Int.isUnit_iff.mp u.isUnit with h | h <;> rw [h] <;> decide

theorem pathSigning :
    open Finset Module Function in
    open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision in
    open scoped Classical in
    ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      IsPath A ↔ TreePaths.Realizable (SignTable.signed A) := by
  intro r n A
  obtain ⟨reduction,_,signedTU⟩ := SignTable.signing A
  constructor
  · rintro ⟨T,P,tree,eq⟩
    have pathTU := (networkMatrices r n T P 0 tree).2.2.2
    have tu := signedTU.mp ⟨_,pathTU,eq⟩
    have pattern (i j) : pathMatrix T P i j = 0 ↔ SignTable.signed A i j = 0 := by
      rw [zero_iff pathTU,zero_iff tu,eq,reduction]
    obtain ⟨s,t,sign⟩ := uniqueSigning r n _ _ pathTU tu pattern
    let x := fun i ↦ decide ((s i : ℤ) = -1)
    let y := fun j ↦ decide ((t j : ℤ) = -1)
    refine ⟨reorient T x,reorient P y,reorient_tree T x tree,?_⟩
    ext i j
    rw [pathMatrix_reorient T P tree,sign]
    simp only [x,y,flip_unit]
    ac_rfl
  rintro ⟨T,P,tree,eq⟩
  exact ⟨T,P,tree,by rw [eq,reduction]⟩

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Decoding witnesses of binary tree-path recognition -/

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TreePaths Polyhedra
open TrimodularIP.Margin
open scoped Classical

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

private def recorded {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (y : Value) :=
  ∃ z, y = .pair (.bit (decide (IsPath A))) z ∧
    (IsPath A → ∃ (T : TreeEdges r) (P : ColumnPairs r n), T.Tree ∧
      (pathMatrix T P).map (Int.castRingHom (ZMod 2)) = A ∧ z = numbers (endpoints T P))

private theorem record {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)) (o : TreePaths.Output)
    (ok : witness (SignTable.signed A) o) :
    recorded A (.pair (.bit (o.1.headD false)) (numbers o.2)) := by
  rcases ok with ⟨no,h⟩ | ⟨T,P,tree,eq,rfl⟩
  · have bad : ¬ IsPath A := fun p ↦ no ((pathSigning A).mp p)
    exact ⟨_,by rw [h,decide_eq_false bad],fun p ↦ (bad p).elim⟩
  have yes := (pathSigning A).mpr ⟨T,P,tree,eq⟩
  exact ⟨_,by rw [decide_eq_true yes]; rfl,
    fun _ ↦ ⟨T,P,tree,by rw [eq,(SignTable.signing A).1],rfl⟩⟩

private theorem runCode (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ recorded (A i)) := by
  have signed := SignTable.signedCode arg.fst arg.snd.fst arg.snd.snd
  apply Procedure.iff_binary.mpr
  refine Gain.Reading.Core.chooseAct (E := binaryEnv src) arg.fst
    (arg.snd.fst.pair signed) fun F data ↦ ?_
  have entries (i j k) : Polyhedra.Ternary (SignTable.signed (A i) j k) := by
    have h := abs_le.mp ((SignTable.signing (A i)).2.1 j k)
    unfold Polyhedra.Ternary
    omega
  obtain ⟨o,word,ok⟩ := machine data.fst data.snd entries
  obtain ⟨flag,coords⟩ := readOutput word
  exact ⟨_,flag.both coords,fun i ↦ record (A i) (o i) (ok i)⟩

private theorem decode (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ valid (A i)) := by
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (runCode arg)
  choose z hz witness using ok
  have raw := code.congr hz
  refine Procedure.branch (C := fun i ↦ IsPath (A i)) raw.fst ?_ ?_
  · choose T P tree eq data using fun i : {i // IsPath (A i)} ↦ witness i.val i.property
    have payload := (raw.snd.pull Subtype.val).congr data
    have rows : Binary src (fun i ↦ .idx (r i)) := Binary.map arg.fst arg.snd.snd fun _ h ↦ h.len
    have dims := (rows.pair arg.snd.fst).pull (fun i : {i // IsPath (A i)} ↦ i.val)
    have out := Binary.map (arg.fst.pull Subtype.val) (dims.pair payload) fun _ h ↦
      endpoints_ok (T := T) (P := P) h.fst.fst h.fst.snd h.snd
    have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
    exact ((yes.pull Subtype.val).pair out).result fun i ↦ .inr ⟨T i,P i,tree i,eq i,rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  exact ((no.pair no).pull Subtype.val).result fun i ↦ .inl ⟨i.property,rfl⟩

theorem realize :
    open Finset Matrix Module Function in
    open Subdivision in
    ∃ (q : ICode) (d e : ℕ),
      ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
        Runs q d e (r+n) (SignTable.source A) (valid A) := by
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (decode (A := SignTable.Request.A) arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨t,v,h,s,time,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨t,_,h,s,time,bits,ok ⟨r,n,A⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PathTest

/-! # Returning the endpoint arrays of a graph presenting the given binary space -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathTest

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

end GroupOptimization.DeltaModularIP.Shared.PathTest

end
