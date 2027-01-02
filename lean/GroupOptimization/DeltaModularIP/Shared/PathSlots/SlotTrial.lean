import GroupOptimization.DeltaModularIP.Shared.PathBundle.Program
import GroupOptimization.DeltaModularIP.Shared.PathPlacement.PathTestsCode

/-! # Assessing one proposed chart by a common-base test -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open TrimodularIP.Margin TrimodularIP.Program Certificates
open scoped Classical

theorem trialCheck :
    open Finset Module Function in
    open PathMarks in
    ∀ {r n m k : ℕ} {g : Fin m → Fin k} {t : Trial r n m} {p : Schema r k m}
      {v : Fin k → Bits r} {X},
      PathBundle.Places t.U (Matrix.of p.w)ᵀ p.group v X →
      assesses g t p ⟨t.allowed ∧ agrees g t.z (p.apply v),p.apply v⟩ := by
  intro r n m k g t p v X place
  constructor
  · rintro ⟨allowed,agree⟩
    exact ⟨allowed,agree,X,place.shape,place.paths,place.offset⟩
  intro y fit good
  exact ⟨⟨fit.1,(good.2 v).2⟩,(good.2 v).1⟩

private theorem openReply {r n m k : ℕ} {t : Trial r n m} {p : Schema r k m}
    {y : Value} (h : PathBundle.reply t.U (Matrix.of p.w)ᵀ p.group y) :
    ∃ z, y = .pair (.bit (decide (p.ready t))) z ∧
      (p.ready t → ∃ v X, PathBundle.Places t.U (Matrix.of p.w)ᵀ p.group v X ∧
        z = matrix (Matrix.of v)) := by
  rcases h with ⟨no,rfl⟩|⟨v,X,place,rfl⟩
  · have miss : ¬p.ready t := no
    exact ⟨_,by rw [decide_eq_false miss]; rfl,fun h ↦ (miss h).elim⟩
  have yes : p.ready t := ⟨v,X,place⟩
  exact ⟨_,by rw [decide_eq_true yes]; rfl,fun _ ↦ ⟨v,X,place,rfl⟩⟩

variable {Ω : Type} {src : Ω → Value} {r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {t : ∀ i, Trial (r i) (n i) (m i)}
    {p : ∀ i, Schema (r i) k (m i)}

private theorem inputCode {E : Env Ω} (arg : SP E (fun i ↦ trialInput (g i) (t i) (p i))) :
    SP E (fun i ↦ PathBundle.input (t i).U (Matrix.of (p i).w)ᵀ (p i).group) := by
  have test := arg.snd.snd.snd.fst
  have schema := arg.snd.snd.snd.snd
  have w := transposeCode schema.snd arg.snd.fst.fst
  exact (arg.fst.both (arg.snd.fst.snd.both test.snd.fst)).both
    ((arg.snd.snd.fst.len.both (Run.const E k)).both (w.both schema.fst))

private theorem answerCode (agr : (
    open Finset Module Function in
    open PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {z y : ∀ i, Fin (m i) → Bits (r i)},
      SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      SP E (fun i ↦ matrix (Matrix.of (y i))) →
      SP E (fun i ↦ .bit (decide (agrees (g i) (z i) (y i)))))) (app : (
    open Finset Module Function in
    open PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {p : ∀ i, Schema (r i) k (m i)} {v : ∀ i, Fin k → Bits (r i)},
      SP E (fun i ↦ (p i).encode) → SP E (fun i ↦ matrix (Matrix.of (v i))) →
      SP E (fun i ↦ matrix (Matrix.of ((p i).apply (v i))))))
    {E : Env Ω} {v : ∀ i, Fin k → Bits (r i)}
    (arg : SP E (fun i ↦ trialInput (g i) (t i) (p i)))
    (val : SP E (fun i ↦ matrix (Matrix.of (v i)))) :
    SP E (fun i ↦ Candidate.encode
      ⟨(t i).allowed ∧ agrees (g i) (t i).z ((p i).apply (v i)),(p i).apply (v i)⟩) := by
  have test := arg.snd.snd.snd.fst
  have out := app (p := p) (v := v) arg.snd.snd.snd.snd val
  have eq := agr (g := g) (z := fun i ↦ (t i).z) (y := fun i ↦ (p i).apply (v i))
    arg.snd.snd.fst test.snd.snd out
  refine ((test.fst.conj eq).both out).congr fun i ↦ ?_
  unfold Candidate.encode
  congr 3

theorem trialCode_of (check : (
    open Finset Module Function in
    open PathMarks in
    ∀ {r n m k : ℕ} {g : Fin m → Fin k} {t : Trial r n m} {p : Schema r k m}
      {v : Fin k → Bits r} {X},
      PathBundle.Places t.U (Matrix.of p.w)ᵀ p.group v X →
      assesses g t p ⟨t.allowed ∧ agrees g t.z (p.apply v),p.apply v⟩)) (agr : (
    open Finset Module Function in
    open PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {z y : ∀ i, Fin (m i) → Bits (r i)},
      SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
      SP E (fun i ↦ matrix (Matrix.of (y i))) →
      SP E (fun i ↦ .bit (decide (agrees (g i) (z i) (y i)))))) (app : (
    open Finset Module Function in
    open PathMarks in
    ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
      {p : ∀ i, Schema (r i) k (m i)} {v : ∀ i, Fin k → Bits (r i)},
      SP E (fun i ↦ (p i).encode) → SP E (fun i ↦ matrix (Matrix.of (v i))) →
      SP E (fun i ↦ matrix (Matrix.of ((p i).apply (v i))))))
    {Ω : Type} {src : Ω → Value} {r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {t : ∀ i, Trial (r i) (n i) (m i)}
    {p : ∀ i, Schema (r i) k (m i)}
    (arg : Binary src (fun i ↦ trialInput (g i) (t i) (p i))) :
    Procedure src (fun i y ↦ ∃ a, assesses (g i) (t i) (p i) a ∧ y = a.encode) := by
  have data := Binary.map arg.fst arg fun _ h ↦ inputCode (g := g) (t := t) (p := p) h
  have dim := (indexBound arg.snd.fst.fst).add (indexBound arg.snd.fst.snd)
  have bound := (dim.add (indexBound data.snd.fst.fst)).add (indexBound data.snd.fst.snd)
  obtain ⟨_,_,_,run⟩ := PathBundle.program
  obtain ⟨y,dat,ans⟩ := subroutine data bound fun i ↦
    run (t i).U (Matrix.of (p i).w)ᵀ (p i).group
  choose z hz wit using fun i ↦ openReply (t := t i) (p := p i) (ans i)
  have raw := (show Binary src y from dat).congr hz
  refine Procedure.branch (C := fun i ↦ (p i).ready (t i)) raw.fst ?_ ?_
  · choose v X place enc using fun i : {i // (p i).ready (t i)} ↦ wit i.val i.property
    have values := (raw.snd.pull Subtype.val).congr enc
    have out := Binary.map (arg.fst.pull Subtype.val) ((arg.pull Subtype.val).pair values)
      fun _ h ↦ answerCode agr app (g := fun i ↦ g i.val) (t := fun i ↦ t i.val)
        (p := fun i ↦ p i.val) (v := v) h.fst h.snd
    exact out.result fun i ↦ ⟨_,check (g := g i.val) (t := t i.val) (p := p i.val) (place i),rfl⟩
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst.fst false
  refine ((no.pair arg.snd.snd.snd.fst.snd.snd).pull Subtype.val).result fun i ↦
    ⟨⟨False,(t i.val).z⟩,⟨fun h ↦ h.elim,fun _ _ good ↦ (i.property good.1).elim⟩,?_⟩
  simp [Candidate.encode]

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Running the candidate tests for both sides of a guide -/

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program

variable {Ω : Type} {src : Ω → Value} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
    {G : ∀ i, Guide (s i) k (m i)}

private theorem oneSide (b : Bool) (seed : Binary src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (arg : Binary src (fun i ↦ designs (g i) (T i) (G i) b)) :
    ∃ Y : ∀ i, Fin (s i) → Candidate (r i) (m i),
      Binary src (fun i ↦ .vec (s i) fun j ↦ (Y i j).encode) ∧
      ∀ i j, assesses (g i) (T i j b) (design (g i) (T i) (G i) j b) (Y i j) := by
  have len : Binary src (fun i ↦ .idx (s i)) := Binary.map seed arg fun _ h ↦ h.len
  let spec := fun i (j : Fin (s i)) z ↦
    ∃ a, assesses (g i) (T i j b) (design (g i) (T i) (G i) j b) a ∧ z = a.encode
  have body : Procedure (fun i : Steps s ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ spec i.1 i.2) := by
    let init := Binary.arg (fun i : Steps s ↦ src i.1) (fun i ↦ .idx i.2.val)
    have start := init.fst.seq (seed.pull Sigma.fst)
    have child := Binary.map start ((init.fst.seq (arg.pull Sigma.fst)).pair init.snd)
      fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
    exact trialCode_of trialCheck agreesCode applyCode (Ω := Steps s)
      (g := fun i ↦ g i.1) (t := fun i ↦ T i.1 i.2 b)
      (p := fun i ↦ design (g i.1) (T i.1) (G i.1) i.2 b) child
  obtain ⟨v,data,ok⟩ := Procedure.tab (p := spec) len body
  choose Y assessesY enc using ok
  exact ⟨Y,data.congr (fun i ↦ congrArg (Value.vec (s i)) (funext (enc i))),assessesY⟩

theorem oneGuide (seed : Binary src (fun _ ↦ .pair (.idx 1) (.rat 1)))
    (arg : Binary src (fun i ↦ batch (g i) (T i) (G i))) :
    Procedure src (fun i z ↦ ∃ Y, handles (g i) (T i) (G i) Y ∧ z = result Y) := by
  obtain ⟨left,lcode,lok⟩ := oneSide (g := g) (T := T) (G := G) false seed arg.fst
  obtain ⟨right,rcode,rok⟩ := oneSide (g := g) (T := T) (G := G) true seed arg.snd
  let Y : ∀ i, Table (s i) (r i) (m i) := fun i j b ↦ if b then right i j else left i j
  have ok (i) : handles (g i) (T i) (G i) (Y i) := by
    intro j b
    cases b
    · exact lok i j
    exact rok i j
  have out := Binary.map seed (lcode.pair rcode) fun _ h ↦
    tableCode (Y := Y) (fun b ↦ by cases b; exact h.fst; exact h.snd)
  exact out.result fun i ↦ ⟨Y i,ok i,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.PathSlots

/-! # Trying all bounded samples and retaining one compatible table -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

theorem designsCode :
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
      {G : ∀ i, Guide (s i) k (m i)},
      SP E (fun i ↦ input (g i) (T i)) → (∀ A, Available E (fun i ↦ G i A)) →
      ∀ b, SP E (fun i ↦ designs (g i) (T i) (G i) b) := designsCode_of chartCode

theorem listAdvice :
    ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)},
      SP E (fun i ↦ input (g i) (T i)) →
      ∃ (d : Ω → ℕ) (G : ∀ i, Fin (d i) → Guide (s i) k (m i)),
        (∀ i, Surjective (G i)) ∧
        SP E (fun i ↦ .vec (d i) fun j ↦ batch (g i) (T i) (G i j)) := listAdvice_of designsCode

variable {Ω : Type} {src : Ω → Value} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}

theorem runAll (hs : ∀ i, 0 < s i) (hm : ∀ i, 0 < m i)
    (arg : Binary src (fun i ↦ input (g i) (T i))) :
    Procedure src (fun i ↦ reply (g i) (T i)) := by
  have lists : Computes (binaryEnv src) fun i y ↦
      ∃ (d : ℕ) (G : Fin d → Guide (s i) k (m i)),
        y = .vec d (fun j ↦ batch (g i) (T i) (G j)) ∧ Surjective G := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun _ h ↦ ?_
    obtain ⟨d,G,sur,code⟩ := listAdvice (g := g) (T := T) h
    exact ⟨_,code,fun i ↦ ⟨_,_,rfl,sur i⟩⟩
  obtain ⟨y,code,inv⟩ := lists
  choose d G eq sur using inv
  have data : Binary src (fun i ↦ .vec (d i) fun j ↦ batch (g i) (T i) (G i j)) :=
    actCongr code eq
  have len : Binary src (fun i ↦ .idx (d i)) := Binary.map arg.fst data fun _ h ↦ h.len
  let spec := fun i (j : Fin (d i)) z ↦ ∃ Y, handles (g i) (T i) (G i j) Y ∧ z = result Y
  have body : Procedure (fun i : Steps d ↦ .pair (src i.1) (.idx i.2.val))
      (fun i ↦ spec i.1 i.2) := by
    let init := Binary.arg (fun i : Steps d ↦ src i.1) (fun i ↦ .idx i.2.val)
    have seed := init.fst.seq (arg.fst.pull Sigma.fst)
    have child := Binary.map seed ((init.fst.seq (data.pull Sigma.fst)).pair init.snd)
      fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
    exact oneGuide (Ω := Steps d) (g := fun i ↦ g i.1)
      (T := fun i ↦ T i.1) (G := fun i ↦ G i.1 i.2) seed child
  obtain ⟨v,out,ans⟩ := Procedure.tab (p := spec) len body
  refine Envelope.collect (R := fun i j ↦ planned (g i) (T i) (G i j)) arg.fst out ?_ ?_
  · intro i j
    obtain ⟨Y,h,eq⟩ := ans i j
    rw [eq]
    exact answer h
  intro i none
  refine .inl ⟨fun yes ↦ ?_,rfl⟩
  obtain ⟨H,b,x,acc,all⟩ := adviceExists (hs i) (hm i) yes
  obtain ⟨j,rfl⟩ := sur i H
  exact none j ⟨b,x,acc,all⟩

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

private structure Request (k : ℕ) where
  s : ℕ
  r : ℕ
  n : ℕ
  m : ℕ
  g : Fin m → Fin k
  T : Task s r n m
  pos : 0 < m

variable {k : ℕ}

private def Request.dim (u : Request k) := u.s + u.r + u.n + u.m
private def Request.src (u : Request k) := input u.g u.T

private theorem dataTime (b : Bool) : Time (@Request.dim k) (fun i ↦ size (data i.T b)) := by
  have rows : Time (@Request.dim k) Request.r := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have cols : Time (@Request.dim k) Request.n := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have count : Time (@Request.dim k) Request.s := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have marks : Time (@Request.dim k) Request.m := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have words : Time (@Request.dim k) (fun i ↦ (data i.T b).words) := by
    have mat := ((rows.mul ((cols.add cols).add (.const 1))).add rows).add (.const 1)
    have pos := ((marks.mul ((rows.add rows).add (.const 1))).add marks).add (.const 1)
    simp only [data,trial,BinaryCode.matrix,BinaryCode.vector,Value.words,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    have cell := ((Small.const 1).add ((mat.add pos).add (.const 1))).add (.const 1)
    exact ((count.mul cell).add count).add (.const 1)
  refine words.add ((Small.const 0).mono fun i ↦ Finset.sup_le fun j _ ↦ ?_)
  exact max_le le_rfl (max_le (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.sup_le fun _ _ ↦ Finset.sup_le fun _ _ ↦ le_rfl))

private theorem sourceTime : Time (@Request.dim k) (fun i ↦ size i.src) := by
  have rows : Time (@Request.dim k) Request.r := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have cols : Time (@Request.dim k) Request.n := Small.base.mono fun _ ↦ by unfold Request.dim; omega
  have marks : Time (@Request.dim k) Request.m := Small.base.mono fun _ ↦ Nat.le_add_left ..
  exact PathSize.pair (.const (size (.pair (.idx 1) (.rat 1))))
    (PathSize.pair (PathSize.pair (PathSize.idx rows) (PathSize.idx cols))
      (PathSize.pair (PathSize.pts (c := Request.g) marks (.const k))
        (PathSize.pair (dataTime false) (dataTime true))))

theorem finishRequest
    (program : ∀ {Ω : Type} {src : Ω → Value} {s r n m : Ω → ℕ}
      {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)},
      (∀ i, 0 < m i) → Binary src (fun i ↦ input (g i) (T i)) →
        Procedure src (fun i ↦ reply (g i) (T i))) : Solve k := by
  have arg : Binary (@Request.src k) Request.src := Act.arg _ rfl
  obtain ⟨y,exec,ok⟩ := Procedure.iff_binary.mp
    (program (g := Request.g) (T := Request.T) Request.pos arg)
  have words : Time (@Request.dim k) (fun u ↦ u.src.words) :=
    sourceTime.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.dim Request.src words) y := exec.rescale sourceTime
  obtain ⟨q,a,b,run⟩ := Act.finish active ok
  exact ⟨q,a,b,fun {_ _ _ _} g T pos ↦ run ⟨_,_,_,_,g,T,pos⟩⟩

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end

/-! # An exact solver for two trials per slot and any fixed number of groups -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

open TrimodularIP.Margin TrimodularIP.Program Certificates

private theorem vacuous {s r n m k : ℕ} (g : Fin m → Fin k) (T : Task s r n m)
    (zero : ¬ 0 < s) :
    reply g T (withResult (.pair (data T false) (data T false))) := by
  let b := fun _ : Fin s ↦ false
  let x := fun (_ : Fin s) (_ : Fin m) ↦ (0 : Bits r)
  have out (i : Fin s) : False := zero ((Nat.zero_le _).trans_lt i.isLt)
  refine .inr ⟨b,x,⟨fun i ↦ (out i).elim,fun i ↦ (out i).elim⟩,?_⟩
  have eq (u v : Fin s → Value) : Value.vec s u = Value.vec s v :=
    congrArg (Value.vec s) (funext fun i ↦ (out i).elim)
  exact congrArg withResult (congrArg₂ Value.pair (eq _ _) (eq _ _))

theorem program : Program := by
  intro k
  apply finishRequest
  intro Ω src s r n m g T hm arg
  have first := arg.snd.snd.snd.fst
  have test : Binary src (fun i ↦ .bit (decide (0 < s i))) :=
    Binary.map arg.fst first fun E h ↦ (Run.zero E).lt h.len
  refine Procedure.branch (C := fun i ↦ 0 < s i) test ?_ ?_
  · exact runAll (Ω := {i // 0 < s i}) (g := fun i ↦ g i.val)
      (T := fun i ↦ T i.val) (fun i ↦ i.property) (fun i ↦ hm i.val) (arg.pull Subtype.val)
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst.fst true
  exact ((yes.pair (first.pair first)).pull Subtype.val).result fun i ↦ vacuous _ _ i.property

end GroupOptimization.DeltaModularIP.Shared.PathSlots

end
