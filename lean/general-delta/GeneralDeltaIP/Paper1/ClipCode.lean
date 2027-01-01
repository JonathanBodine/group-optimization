import GeneralDeltaIP.Paper1.Clip
import GeneralDeltaIP.Encoding.Shift
import GeneralDeltaIP.Pricing.Replicate
import TrimodularIP.Timing.WindowCode

/-! # Programs for finite windows and translated targets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates

open TrimodularIP.Program
open scoped Classical

namespace Local.Cut

variable {D : ℕ} {Ω : Type*} {E : Env Ω} {J : Ω → Center.Data} {F : ∀ i, Cut (J i) D}

theorem limitsCode (a : SP E (fun i ↦ (J i).input)) (f : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ .integerVector (F i).lo) ∧ SP E (fun i ↦ .integerVector (F i).hi) := by
  have v := a.snd.snd.snd
  constructor
  · refine f.snd.fst.len.vector fun _ l j ↦ ?_
    have x := (v.fst.pull l).get (i := fun i ↦ i.2) j
    have y := (f.snd.fst.pull l).entry j
    exact (x.fst.holds.iteQ (y.maxQ x.snd) y).congr fun i ↦ by
      cases he : (J i.1).sys.lower i.2 <;> simp [lo, low, he]
  refine f.snd.snd.len.vector fun _ l j ↦ ?_
  have x := (v.snd.fst.pull l).get (i := fun i ↦ i.2) j
  have y := (f.snd.snd.pull l).entry j
  exact (x.fst.holds.iteQ (y.minQ x.snd) y).congr fun i ↦ by
    cases he : (J i.1).sys.upper i.2 <;> simp [hi, high, he]

theorem testCode (a : SP E (fun i ↦ (J i).input)) (f : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ .bit (decide ((F i).lo ≤ (F i).hi))) := by
  obtain ⟨l,u⟩ := limitsCode (F := F) a f
  refine (l.len.all (R := fun i j ↦ (F i).lo j ≤ (F i).hi j) ?_).iff fun i ↦ Iff.rfl
  intro _ k j
  exact (((l.pull k).entry j).leQ ((u.pull k).entry j)).iff fun _ ↦ Int.cast_le

theorem widthsCode (a : SP E (fun i ↦ (J i).input)) (f : SP E (fun i ↦ (F i).input)) :
    SP E (fun i ↦ Pricing.widths (F i).widths) := by
  obtain ⟨l,u⟩ := limitsCode (F := F) a f
  exact TrimodularIP.Short.Translation.widthsCode l u
    ((((Run.const E 2).mul l.len).mul a.fst.fst.len).mul (Run.const E D))
    (fun i ↦ (F i).width_le)

theorem queryCode (s : ∀ i, E.oracle i = silent) (a : SP E (fun i ↦ (J i).input))
    (f : SP E (fun i ↦ (F i).input)) :
    ISP E (fun i ↦ (F i).query.input) := by
  obtain ⟨l,u⟩ := limitsCode (F := F) a f
  have lab : ISP E (fun i ↦ ((F i).shift (J i).L).input) := by
    refine (a.fst.evaluateZ (x := fun i ↦ (F i).lo) l s).share s fun _ k t ↦ ?_
    have v := a.fst.pull k
    exact (v.fst.both (v.snd.fst.both
      (v.labellingGroup.groupSub (a := fun i ↦ (J i).L.r)
        (b := fun i ↦ evaluate (J i).L.γ (F i).lo) v.snd.snd t))).integer (k.silent s)
  have rhs := a.snd.snd.fst.subHeights (a.snd.fst.matrixVecZ l)
  have cost := integralCode (clearProgram a.snd.snd.snd.snd.snd)
  have lower : SP E (fun i ↦ .ends fun _ : Fin (J i).n ↦ some 0) := by
    refine l.len.vec fun B _ _ ↦ ?_
    exact ((Run.yes B).both (.zeroQ B)).congr fun _ ↦ by simp [Value.endpoint]
  have upper : SP E (fun i ↦ .ends fun j ↦ some ((F i).hi j - (F i).lo j)) := by
    refine u.len.vec fun B k j ↦ ?_
    exact ((Run.yes B).both (((u.subHeights l).pull k).entry j)).congr fun _ ↦ rfl
  exact lab.pair ((a.snd.fst.both (rhs.both (lower.both (upper.both cost)))).integer s)

end Local.Cut

end GroupOptimization.GeneralDeltaIP.Paper.S1
