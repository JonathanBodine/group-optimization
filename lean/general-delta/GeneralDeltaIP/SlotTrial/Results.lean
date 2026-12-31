import GeneralDeltaChallenges.SlotTrial
import GeneralDeltaIP.PathBundleProgram.Results

/-! # Assessing one proposed chart by a common-base test -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open TrimodularIP.Margin TrimodularIP.Program Certificates
open scoped Classical

theorem trialCheck : TrialCheck := by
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

private theorem answerCode (agr : AgreesCode) (app : ApplyCode)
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

theorem trialCode_of (check : TrialCheck) (agr : AgreesCode) (app : ApplyCode)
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

end GroupOptimization.GeneralDeltaIP.PathSlots
