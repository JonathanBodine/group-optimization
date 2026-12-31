import GeneralDeltaChallenges.SlotAnswer
import GeneralDeltaIP.SlotTable.Results
import GeneralDeltaIP.SlotTrial.Results
import GeneralDeltaIP.SlotSchemeCode.Results

/-! # Running the candidate tests for both sides of a guide -/

namespace GroupOptimization.GeneralDeltaIP.PathSlots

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

end GroupOptimization.GeneralDeltaIP.PathSlots
