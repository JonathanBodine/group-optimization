import GroupOptimization.DeltaModularIP.Shared.RecoverGraph.GraphDistanceIP
import GroupOptimization.DeltaModularIP.Shared.RecoverRegular.RegularMin

/-! # Regular approximations from graph recovery on either side of duality -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Module GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program Certificates
open scoped Classical

private theorem unpack {n b : ℕ} {U : Space n} {v : Value}
    (h : RecoverGraph.output U b (RecoverGraph.limit b) v) :
    ∃ (t : Bool) (w : Value), v = .pair (.bit t) w ∧
      (t = false → ¬ RecoverGraph.near U b) ∧
      (t = true → ∃ (p : ℕ) (a c : Fin n → Fin p),
        codimSum U (Subdivision.tension (ZMod 2) a c) ≤ RecoverGraph.limit b ∧
        w = graph a c) := by
  rcases h with ⟨bad,rfl⟩ | ⟨p,a,c,h,rfl⟩
  · exact ⟨false,_,rfl,fun _ ↦ bad,fun h ↦ by contradiction⟩
  exact ⟨true,_,rfl,fun h ↦ by contradiction,fun _ ↦ ⟨p,a,c,h,rfl⟩⟩

private theorem smallTerminal {n b : ℕ} (U : Space n) (hn : n ≤ 10) :
    close U (max (RecoverGraph.limit b) 10) 0 := by
  have eq : space (0 : Mat n) = ⊥ := by
    apply le_bot_iff.mp
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (⊥ : Space n).zero_mem
  rw [close,eq]
  refine ⟨regular_bot,?_⟩
  have dim : finrank (ZMod 2) U ≤ n := by simpa using U.finrank_le
  simp only [codimSum,deficit,finrank_bot,Nat.zero_sub,add_zero]
  exact (Nat.sub_le _ _).trans (dim.trans (hn.trans (le_max_right ..)))

private theorem flip (dualCost : (
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2)),
      codimSum (dual U) (dual W) = codimSum U W)) {n b : ℕ} {U : Space n} {B : Mat n}
    (h : close (Binary.dual U) b B) : close U b (checks B) := by
  rw [close,BinaryCode.dual]
  refine ⟨h.1.dual,?_⟩
  rw [← dualCost,dual_dual]
  exact h.2

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

private theorem attempt (inc : (
    open Finset Matrix Function in
    ∀ {n p : ℕ} (a c : Fin n → Fin p),
      space (incidence a c) = Subdivision.tension (ZMod 2) a c ∧ Regular (space (incidence a c)))) (build : (
    open Finset Matrix Function in
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {a c : ∀ i, Fin (n i) → Fin (p i)},
      SP E (fun i ↦ graph (a i) (c i)) → SP E (fun i ↦ matrix (incidence (a i) (c i))))) (b : ℕ)
    (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    ∃ (C : Ω → Prop) (B : ∀ i : {i // C i}, Mat (n i.val)),
      Binary src (fun i ↦ .bit (decide (C i))) ∧
      Binary (src ∘ Subtype.val) (fun i ↦ matrix (B i)) ∧
      (∀ i, close (space (A i.val)) (max (RecoverGraph.limit b) 10) (B i)) ∧
      ∀ i, ¬ C i → ¬ RecoverGraph.near (space (A i)) b := by
  obtain ⟨_,_,_,run⟩ := RecoverGraph.recovery b
  have rows : Binary src (fun i ↦ .idx (r i)) :=
    Binary.map arg.fst arg.snd.snd fun _ h ↦ h.len
  have dim := (indexBound rows).add (indexBound arg.snd.fst)
  obtain ⟨v,dat,ok⟩ := subroutine arg dim fun i ↦ run (A i)
  choose t w eq no yes using fun i ↦ unpack (ok i)
  have raw := (show Binary src v from dat).congr eq
  choose p a c cost enc using fun i : {i // t i = true} ↦ yes i.val i.property
  refine ⟨fun i ↦ t i = true,fun i ↦ table (incidence (a i) (c i)),
    raw.fst.congr (fun _ ↦ by simp),?_,?_,fun i h ↦ no i (Bool.eq_false_iff.mpr h)⟩
  · have edges := (raw.snd.pull Subtype.val).congr enc
    exact Binary.map (arg.fst.pull Subtype.val) ((arg.snd.fst.pull Subtype.val).pair edges)
      fun _ h ↦ tableCode h.fst (build (a := a) (c := c) h.snd)
  intro i
  rw [close,(sweep _).2]
  refine ⟨(inc _ _).2,?_⟩
  rw [(inc _ _).1]
  exact (cost i).trans (le_max_left ..)

private theorem terminalCode (inc : (
    open Finset Matrix Function in
    ∀ {n p : ℕ} (a c : Fin n → Fin p),
      space (incidence a c) = Subdivision.tension (ZMod 2) a c ∧ Regular (space (incidence a c)))) (build : (
    open Finset Matrix Function in
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {a c : ∀ i, Fin (n i) → Fin (p i)},
      SP E (fun i ↦ graph (a i) (c i)) → SP E (fun i ↦ matrix (incidence (a i) (c i))))) (dualCost : (
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2)),
      codimSum (dual U) (dual W) = codimSum U W))
    (b : ℕ) (arg : Binary src (fun i ↦ SignTable.source (A i))) :
    Procedure src (fun i ↦ shortcut (space (A i)) b) := by
  have yes : Binary src (fun _ ↦ .bit true) := Act.bool arg.snd.fst true
  have no : Binary src (fun _ ↦ .bit false) := Act.bool arg.snd.fst false
  have tiny : Binary src (fun i ↦ .bit (decide (n i ≤ 10))) :=
    Binary.map arg.fst arg.snd.fst fun F h ↦ h.le (Run.const F 10)
  refine Procedure.branch (C := fun i ↦ n i ≤ 10) tiny ?_ ?_
  · have zero : Binary src (fun i ↦ matrix (0 : Mat (n i))) :=
      Binary.map arg.fst arg.snd.fst fun _ h ↦ h.vec fun _ l _ ↦
        (h.pull l).vec fun F _ _ ↦ (Run.no F).congr fun _ ↦ by simp
    exact ((yes.pair zero).pull Subtype.val).result fun i ↦ .inr ⟨0,smallTerminal _ i.property,rfl⟩
  obtain ⟨C,B,test,mat,good,miss⟩ := attempt inc build b arg
  let large := fun i : {i // ¬ n i ≤ 10} ↦ i.val
  refine Procedure.branch (C := fun i ↦ C (large i)) (test.pull large) ?_ ?_
  · let pick := fun i : {i // C (large i)} ↦ (⟨large i.val,i.property⟩ : {i // C i})
    exact ((yes.pull (Subtype.val ∘ pick)).pair (mat.pull pick)).result fun i ↦
      .inr ⟨_,good (pick i),rfl⟩
  let rest := fun i : {i // ¬ C (large i)} ↦ large i.val
  have dualMat : Binary src (fun i ↦ matrix (checks (A i))) :=
    Binary.map arg.fst arg.snd fun _ h ↦ dualCode h.fst h.snd
  have dualArg : Binary src (fun i ↦ SignTable.source (checks (A i))) :=
    arg.fst.pair (arg.snd.fst.pair dualMat)
  obtain ⟨D,W,test',mat',good',miss'⟩ := attempt inc build b dualArg
  refine Procedure.branch (C := fun i ↦ D (rest i)) (test'.pull rest) ?_ ?_
  · have out : Binary (src ∘ Subtype.val) (fun i ↦ matrix (checks (W i))) :=
      Binary.map (arg.fst.pull Subtype.val) ((arg.snd.fst.pull Subtype.val).pair mat')
        fun _ h ↦ dualCode h.fst h.snd
    let pick := fun i : {i // D (rest i)} ↦ (⟨rest i.val,i.property⟩ : {i // D i})
    refine ((yes.pull (Subtype.val ∘ pick)).pair (out.pull pick)).result fun i ↦
      .inr ⟨_,flip dualCost ?_,rfl⟩
    have h := good' (pick i)
    rw [BinaryCode.dual] at h
    exact h
  refine ((no.pair no).pull (rest ∘ Subtype.val)).result fun i ↦ .inl ⟨?_,rfl⟩
  have denied := miss' (rest i.val) i.property
  rw [BinaryCode.dual] at denied
  exact fun h ↦ h.elim i.val.val.property fun h' ↦
    h'.elim (miss _ i.val.property) denied

theorem terminal_of (inc : (
    open Finset Matrix Function in
    ∀ {n p : ℕ} (a c : Fin n → Fin p),
      space (incidence a c) = Subdivision.tension (ZMod 2) a c ∧ Regular (space (incidence a c)))) (build : (
    open Finset Matrix Function in
    ∀ {Ω : Type} {E : Env Ω} {n p : Ω → ℕ} {a c : ∀ i, Fin (n i) → Fin (p i)},
      SP E (fun i ↦ graph (a i) (c i)) → SP E (fun i ↦ matrix (incidence (a i) (c i))))) (dualCost : (
    open Finset Matrix Function in
    ∀ {ι : Type} [Fintype ι] (U W : Submodule (ZMod 2) (ι → ZMod 2)),
      codimSum (dual U) (dual W) = codimSum U W)) :
    open Finset Matrix Function in
    ∀ b, ∃ (q : ICode) (d e : ℕ), ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (SignTable.source A) (shortcut (space A) b) := by
  intro b
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp
    (terminalCode (A := SignTable.Request.A) inc build dualCost b arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨t,v,h,s,time,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨t,_,h,s,time,bits,ok ⟨r,n,A⟩⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Handling a graphic or cographic comparison at a fixed budget -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

theorem terminal_ok :
    ∀ b, ∃ (q : ICode) (d e : ℕ), ∀ {r n : ℕ} (A : Matrix (Fin r) (Fin n) (ZMod 2)),
      Runs q d e (r+n) (SignTable.source A) (shortcut (space A) b) := terminal_of incidence_ok incidenceCode dualCost

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end

/-! # Search by strictly decreasing the cardinality of a ready shore -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates BinaryCode Binary
open TrimodularIP.Margin TrimodularIP.Program TrimodularIP.RepresentativeCode
open scoped Classical

variable {n b h k : ℕ} {A : Mat n} {z : Value}

private def frame (A : Mat n) (b h k : ℕ) (v : Value) :=
  (∃ y, answer (space A) b h y ∧ v = .pair (.bit true) y) ∨
    ∃ S : Finset (Fin n), ready (space A) b S ∧ k + S.card ≤ n ∧ v = .pair (.bit false) (.mask S)

private theorem initial (A : Mat n) (b h : ℕ) :
    frame A b h 0 (.pair (.bit false) (.mask (Finset.univ : Finset (Fin n)))) := by
  refine .inr ⟨Finset.univ,⟨by simp [order],?_⟩,by simp,rfl⟩
  have zero (V : Space n) (hs : onSet V (Finset.univᶜ : Finset (Fin n))) : V = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    exact funext fun i ↦ hs x hx i (by simp)
  obtain ⟨up,lo,_⟩ := shores (space A) Finset.univᶜ
  rw [clear,zero _ up,zero _ lo]
  exact ⟨regular_bot,regular_bot⟩

private theorem frameSize (hz : frame A b h k z) :
    ∃ B : Mat n, size z ≤ size (matrix B) + n + n + 10 := by
  rcases hz with ⟨y,hy,rfl⟩ | ⟨S,_,_,rfl⟩
  · rcases hy with ⟨_,rfl⟩ | ⟨B,_,rfl⟩
    · exact ⟨A,le_trans (show size (.pair (.bit true) noResult) ≤ 10 from by decide)
        (Nat.le_add_left ..)⟩
    refine ⟨B,?_⟩
    apply (size_pair ..).trans
    have bound : size (withResult (matrix B)) ≤ 1 + size (matrix B) + 1 := size_pair ..
    change 1 + _ + 1 ≤ _
    omega
  refine ⟨A,(size_pair ..).trans ?_⟩
  have empty : (Value.mask S).width ≤ 0 := Finset.sup_le fun _ _ ↦ le_rfl
  have words : (Value.mask S).words = n + n + 1 := by
    simp [Value.mask,Value.words]
  change 1 + ((Value.mask S).words + (Value.mask S).width) + 1 ≤ _
  omega

private theorem update {Ω : Type} {src : Ω → Value} {d j : Ω → ℕ}
    {M : ∀ i, Mat (d i)} {v : Ω → Value} (step : Advance b h)
    (arg : Binary src (fun i ↦ SignTable.source (M i)))
    (raw : Binary src v) (ok : ∀ i, frame (M i) b h (j i) (v i)) :
    Procedure src (fun i ↦ frame (M i) b h (j i + 1)) := by
  let pending (i : Ω) := {S : Finset (Fin (d i)) // ready (space (M i)) b S ∧ j i + S.card ≤ d i}
  let done (i : Ω) := {y : Value // answer (space (M i)) b h y}
  refine Gain.tagged (A := pending) (B := done) (fun _ S ↦ .mask S.val) (fun _ y ↦ y.val)
    raw ?_ ?_ ?_
  · intro i
    rcases ok i with ⟨y,hy,eq⟩ | ⟨S,hs,le,eq⟩
    · exact .inr ⟨⟨y,hy⟩,eq⟩
    exact .inl ⟨⟨S,hs,le⟩,eq⟩
  · intro Ξ p S mask
    obtain ⟨q,a,c,run⟩ := step
    have inp := arg.pull p
    obtain ⟨y,code,ans⟩ := subroutine (inp.pair mask) (indexBound inp.snd.fst)
      fun i ↦ run (M (p i)) (S i).val (S i).property.1
    refine (show Binary _ y from code).result fun i ↦ ?_
    rcases ans i with out | ⟨R,hr,lt,eq⟩
    · exact .inl out
    have := (S i).property.2
    exact .inr ⟨R,hr,by omega,eq⟩
  intro Ξ p y data
  have yes : Binary (fun i ↦ src (p i)) (fun _ ↦ .bit true) :=
    Act.bool (arg.pull p).snd.fst true
  exact (yes.pair data).result fun i ↦ .inl ⟨_,(y i).property,rfl⟩

private theorem loop {Ω : Type} {d : Ω → ℕ} (M : ∀ i, Mat (d i)) (step : Advance b h) :
    Procedure (fun i ↦ SignTable.source (M i)) (fun i ↦ answer (space (M i)) b h) := by
  let src := fun i ↦ SignTable.source (M i)
  let count := fun i ↦ d i + 1
  let X := fun i k ↦ {v // frame (M i) b h k v}
  let enc := fun i k (v : X i k) ↦ v.val
  let init := fun i ↦ (⟨_,initial (M i) b h⟩ : X i 0)
  have arg : Binary src src := Act.arg _ rfl
  have dim : Binary src (fun i ↦ .idx (d i)) := arg.snd.fst
  have total : Binary src (fun i ↦ .idx (count i)) :=
    Binary.map arg.fst dim fun E l ↦ l.add (Run.const E 1)
  have all : Binary src (fun i ↦ .mask (Finset.univ : Finset (Fin (d i)))) :=
    Binary.map arg.fst dim fun _ l ↦ l.mask fun F _ _ ↦ (Run.yes F).congr fun _ ↦ by simp
  have no : Binary src (fun _ ↦ .bit false) := Act.bool dim false
  have iter : ∃ out : ∀ i, X i (count i), Binary src (fun i ↦ (out i).val) := by
    refine iterate (X := X) (init := init) (enc := enc) total (no.pair all) ?_ ?_
    · let f := fun i : States count X ↦ i.1.1
      choose B sizeB using fun i : States count X ↦ frameSize i.2.property
      have rows := (indexBound dim).pull f
      exact ((((PathSize.mat (A := B) rows rows).add rows).add rows).add (.const 10)).mono sizeB
    intro Ξ y p k x _ input _ state
    obtain ⟨z,code,ok⟩ := Procedure.iff_binary.mp
      (update (M := fun i ↦ M (p i)) (j := k) step input state fun i ↦ (x i).property)
    exact ⟨fun i ↦ ⟨z i,ok i⟩,code⟩
  obtain ⟨out,code⟩ := iter
  have complete (i : Ω) : ∃ y, answer (space (M i)) b h y ∧ (out i).val = .pair (.bit true) y := by
    apply (out i).property.resolve_right
    rintro ⟨S,_,le,_⟩
    unfold count at le
    omega
  choose y ok eq using complete
  exact (code.congr eq).snd.result ok

private structure Request where
  n : ℕ
  A : Mat n

private def Request.src (i : Request) := SignTable.source i.A

theorem searchStep :
    open Finset Matrix Module Function in
    open PathTest in
    ∀ b h, Advance b h → Search b h := by
  intro b h step
  obtain ⟨y,code,ok⟩ := Procedure.iff_binary.mp (loop Request.A step)
  have time : Time Request.n (fun i ↦ size i.src) :=
    SignTable.sourceTime (A := Request.A) Small.base Small.base
  have words : Time Request.n (fun i ↦ i.src.words) := time.mono fun _ ↦ Nat.le_add_right ..
  have active : Act (make Request.n Request.src words) y := code.rescale time
  obtain ⟨q,a,c,run⟩ := Act.finish active ok
  exact ⟨q,a,c,fun {_} A ↦ run ⟨_,A⟩⟩

end GroupOptimization.DeltaModularIP.Shared.RecoverRegular

end
