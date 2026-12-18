import GroupOptimization.GroupConstrainedIP.Lemmas.Displacement.ShiftCode

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Displacement
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

open Center
universe v
variable {Ω : Type v} {E : Env Ω} {I : Ω → Data} {t : Ω → Bool}
  {x d : ∀ i, Vec ℤ (I i).n} {X Y : Ω → Value} {r z : Ω → ℤ} {a : Ω → Option ℤ}

theorem readPoint (ok : LPCorrect s) (ht : ∀ i, TotallyUnimodular (I i).sys.T)
    (h : SP E X)
    (e : ∀ i, raw s (I i) = package true (t i) (.pair (X i) (Y i))) :
    SP E (fun i ↦ .integerVector (point (I i).n (X i))) := by
  let v := fun i ↦ decode (I i).n (X i)
  have hX (i) : X i = .fractions (v i) :=
    Intervals.primal (w := opposite (I i).c) (x := X i) (y := Y i) (t := t i)
      (validRaw ok (I i)) (e i)
  have f : SP E (fun i ↦ .fractions (v i)) := h.congr hX
  refine f.fractionValues.congr fun i ↦ congrArg Value.rats ?_
  have g := integralReply (w := (I i).c) (b := (I i).sys.b) (l := (I i).sys.lower)
    (u := (I i).sys.upper) (t := t i) (y := Y i) ok (ht i) (v := v i)
    (by rw [← hX];exact e i)
  exact g.symm.trans (congrArg (fun x ↦ intVec ℚ (point (I i).n x)) (hX i).symm)

theorem successCode (ok : LPCorrect s) (tu : ∀ i, TotallyUnimodular (I i).sys.T)
    (h : SP E (fun i ↦ (I i).input))
    (ht : SP E (fun i ↦ .bit (t i))) (hx : SP E X) (hy : SP E Y)
    (e : ∀ i, raw s (I i) = package true (t i) (.pair (X i) (Y i)))
    (hs : ∀ i, E.oracle i = silent) :
    ISP E (fun i ↦ issue (I i) (raw s (I i))) := by
  have hp := readPoint ok tu hx e
  have hd : SP E (fun i ↦ .integerVector (saved (I i) (t i) (X i) (Y i))) := by
    apply ht.holds.branchOn
    · intro D l
      exact (hp.pull l).congr fun i ↦ by simp [saved,i.2]
    intro D l
    have v : SP D (fun i ↦ .fractions (decode (I i.1).n (Y i.1))) := by
      refine (hy.pull l).congr fun i ↦ ?_
      exact rayShape (w := opposite (I i.1).c) (u := X i.1) (validRaw ok (I i.1))
        (by rw [e,Bool.eq_false_iff.mpr i.2])
    exact (stepProgram (h.fst.fst.len.pull l) v).congr fun i ↦ by simp [saved,i.2]
  simp only [e,package,issue,ite_true]
  exact packageCode h ht hp hd hs

end GroupOptimization.GroupConstrainedIP.Displacement
