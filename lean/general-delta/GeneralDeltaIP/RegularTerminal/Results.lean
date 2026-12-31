import GeneralDeltaChallenges.RecoverTerminal
import GeneralDeltaIP.GraphDistanceIP.Results
import GeneralDeltaIP.BinaryAlgebra.Results
import GeneralDeltaIP.Regularity.Closure
import GeneralDeltaIP.SignFinish.Results

/-! # Regular approximations from graph recovery on either side of duality -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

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

private theorem small {n b : ℕ} (U : Space n) (hn : n ≤ 10) :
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

private theorem flip (dualCost : DualCost) {n b : ℕ} {U : Space n} {B : Mat n}
    (h : close (Binary.dual U) b B) : close U b (checks B) := by
  rw [close,BinaryCode.dual]
  refine ⟨h.1.dual,?_⟩
  rw [← dualCost,dual_dual]
  exact h.2

variable {Ω : Type} {src : Ω → Value} {r n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}

private theorem attempt (inc : Incidence) (build : IncidenceCode) (b : ℕ)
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

private theorem terminalCode (inc : Incidence) (build : IncidenceCode) (dualCost : DualCost)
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
    exact ((yes.pair zero).pull Subtype.val).result fun i ↦ .inr ⟨0,small _ i.property,rfl⟩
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

theorem terminal_of (inc : Incidence) (build : IncidenceCode) (dualCost : DualCost) :
    Terminal := by
  intro b
  have arg : Binary SignTable.Request.data SignTable.Request.data := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := Procedure.iff_binary.mp
    (terminalCode (A := SignTable.Request.A) inc build dualCost b arg)
  obtain ⟨q,d,e,run⟩ := SignTable.finish code
  refine ⟨q,d,e,fun {r n} A ↦ ?_⟩
  obtain ⟨t,v,h,s,time,bits,rfl⟩ := run ⟨r,n,A⟩
  exact ⟨t,_,h,s,time,bits,ok ⟨r,n,A⟩⟩

end GroupOptimization.GeneralDeltaIP.RecoverRegular
