import GeneralDeltaChallenges.RecoverIP
import GeneralDeltaIP.GraphColumnCode.Results
import GeneralDeltaIP.GraphOddIP.Results
import GeneralDeltaIP.GraphWith.Results
import GeneralDeltaIP.Cost.Basic

/-! # Solving integer programs using a recovered nearby graph -/

namespace GroupOptimization.GeneralDeltaIP.RecoverGraph

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open Gain.Reading Actual Saturation PathTest BinaryCode
open scoped Classical

private theorem noOdd (I : Instance) (zero : I.n = 0) :
    (GraphGuide.oddExceptions I.A).card ≤ 0 := by
  let _ : IsEmpty (Fin I.n) := ⟨fun j ↦ by have := j.isLt; omega⟩
  simp [GraphGuide.oddExceptions]

private theorem active {b k D : ℕ} (recover : At b k) (pos : 0 < D)
    {Ω : Type} {E : Env Ω} {I : Ω → Instance} (arg : Act E (fun i ↦ (I i).input))
    (promise : ∀ i, (I i).Promised D) (nearby : ∀ i, near (modTwo (readings ℚ (I i).A)) b)
    (nonzero : ∀ i, 0 < (I i).n) :
    Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a := by
  have seed := Program.seedOfFull (I := I) arg (fun i ↦ (promise i).1) nonzero
  have reduced : Computes E (fun i y ↦
      ∃ A : Matrix (Fin (I i).n) (Fin (I i).m) (ZMod 2),
        y = matrix A ∧ space A = modTwo (readings ℚ (I i).A)) := by
    refine Core.chooseAct seed arg fun F data ↦ ?_
    obtain ⟨A,code,eq⟩ := columnCode D (I := I) data promise
    exact ⟨_,code,fun i ↦ ⟨A i,rfl,eq i⟩⟩
  obtain ⟨_,data,spec⟩ := reduced
  choose A hA space_eq using spec
  have rows := arg.fst.len
  have cols := arg.snd.snd.len
  have input : Act E (fun i ↦ SignTable.source (A i)) :=
    seed.pair (rows.pair (actCongr data hA))
  obtain ⟨_,_,_,run⟩ := recover
  obtain ⟨out,code,ok⟩ := subroutine input ((indexBound cols).add (indexBound rows))
    fun i ↦ run (A i)
  have obtained (i : Ω) : ∃ (p : ℕ) (a c : Fin (I i).m → Fin p),
      GraphGuide.close (I i) a c k ∧ out i = withResult (graph a c) := by
    have valid : output (space (A i)) b k (out i) := ok i
    rw [space_eq] at valid
    rcases valid with bad | ⟨p,a,c,bound,eq⟩
    · exact (bad.1 (nearby i)).elim
    exact ⟨p,a,c,(Binary.distance_le_codimSum _ _).trans bound,eq⟩
  choose p a c close eq using obtained
  have graphCode : Act E (fun i ↦ graph (a i) (c i)) := (actCongr code eq).snd
  have dim := ((indexBound rows).add (indexBound cols)).add (indexBound graphCode.fst)
  obtain ⟨_,_,_,solve⟩ := GraphGuide.withGraph D k pos
  exact subroutine (arg.pair graphCode) dim fun i ↦ solve (I i) (a i) (c i) (promise i) (close i)

theorem nearIP : NearIP := by
  intro b k recover D pos
  apply Program.finish
  intro Ω E I arg h
  let C := fun i ↦ (I i).n = 0
  refine branchAct (C := C) arg.snd.snd.len.empty ?_ ?_
  · obtain ⟨_,_,_,run⟩ := GraphGuide.oddIP D 0 pos
    have inp := actOn arg C
    have dim := (indexBound inp.fst.len).add (indexBound inp.snd.snd.len)
    exact subroutine inp dim fun i ↦ run (I i.val) ⟨(h i.val).1,noOdd _ i.property⟩
  exact active recover pos (I := fun i : {i // ¬ C i} ↦ I i.val)
    (actOn arg (fun i ↦ ¬ C i)) (fun i ↦ (h i.val).1) (fun i ↦ (h i.val).2)
    (fun i ↦ Nat.pos_of_ne_zero i.property)

end GroupOptimization.GeneralDeltaIP.RecoverGraph
