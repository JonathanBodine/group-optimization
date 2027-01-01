import GeneralDeltaIP.AstraPricing.Policy
import GeneralDeltaIP.Paper1.ReadPoint

/-! # Arithmetic on the original box, without an index bound on the radix -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Job

variable {k : ℕ} {Ω : Type} {E : Env Ω} {J : Ω → Job k} {m : Ω → ℕ}
  {X : ∀ i, (J i).Point} {L : ∀ i, List (J i).Point} {A : Ω → Quote k}

theorem radixCode (a : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ .rat (J i).Q) := by
  have s := a.fst.sumQ (x := fun i j ↦ (((J i).u j - (J i).l j : ℤ):ℚ))
    fun _ t j ↦ ((a.snd.snd.snd.snd.pull t).entry j).subZ
      ((a.snd.snd.snd.fst.pull t).entry j)
  exact ((Run.literalInt E 2).addQ s).congr fun _ ↦ by simp [Q]

theorem residualCode (a : SP E (fun i ↦ (J i).data))
    (x : SP E (fun i ↦ .integerVector (X i))) :
    SP E (fun i ↦ .integerVector ((J i).residual (X i))) := by
  have u := a.snd.fst.fst.matrixVecZ x
  exact u.len.vector fun _ l j ↦ ((u.pull l).entry j).subZ ((a.snd.fst.snd.pull l).entry j)

theorem lowCode (a : SP E (fun i ↦ (J i).data)) :
    SP E (fun i ↦ .rat (J i).low) := by
  refine (a.fst.sumQ (x := fun i j ↦ ((min ((J i).p j * (J i).l j)
    ((J i).p j * (J i).u j) : ℤ) : ℚ)) ?_).congr fun _ ↦ by simp [low]
  intro _ l j
  have f := a.snd.snd.pull l
  have p := f.fst.entry j
  exact ((p.mulQ (f.snd.fst.entry j)).minQ (p.mulQ (f.snd.snd.entry j))).congr fun _ ↦ by simp

theorem profitCode (a : SP E (fun i ↦ (J i).data))
    (x : SP E (fun i ↦ .integerVector (X i))) :
    SP E (fun i ↦ .rat ((J i).profit (X i))) := by
  have q := radixCode a
  have s := (q.powQ a.fst).mulQ ((a.snd.snd.fst.dot x).subQ (lowCode a))
  have r : SP E (fun i ↦ .rat (∑ j, ((J i).Q:ℚ)^j.val * ((X i j:ℚ) - (J i).l j))) := by
    refine a.fst.sumQ fun _ l j ↦ ?_
    exact ((q.pull l).powQ j).mulQ (((x.pull l).entry j).subQ ((a.snd.snd.snd.fst.pull l).entry j))
  exact (((Run.oneQ E).addQ s).addQ r).congr fun _ ↦ by simp [profit,dotProduct]

theorem cCode (a : SP E (fun i ↦ (J i).data)) : SP E (fun i ↦ .integerVector (J i).c) := by
  have q := radixCode a
  refine a.fst.vector fun _ l j ↦ ?_
  exact ((((q.powQ a.fst).pull l).mulQ ((a.snd.snd.fst.pull l).entry j)).addQ
    ((q.pull l).powQ j)).congr fun _ ↦ by simp [c]

theorem askCode (a : SP E (fun i ↦ (J i).data)) (p : SP E (fun i ↦ (A i).encode)) :
    SP E (fun i ↦ .integerVector ((J i).ask (A i))) := by
  have t : SP E (fun i ↦ .integerMatrix (J i).Fᵀ) := by
    refine a.fst.vec fun _ l j ↦ (a.snd.fst.fst.len.pull l).vector fun _ r s ↦ ?_
    exact ((a.snd.fst.fst.pull (r.trans l)).get (i := fun i ↦ i.2) s).entry (j.pull r)
  have h := t.matrixVecZ p.fst
  refine a.fst.vector fun _ l j ↦ ?_
  exact (((p.snd.snd.pull l).mulQ (((cCode a).pull l).entry j)).subQ
    ((h.pull l).entry j)).congr fun _ ↦ by simp [ask]

end Job

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
