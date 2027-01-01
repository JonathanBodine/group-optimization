import GeneralDeltaIP.Paper2.LPResponse

/-! # Compiling standard-form LP input and output conversions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {m n : ℕ}

open Certificates

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}

theorem rhs_code {b : ∀ i, Fractions (m i)} (h : SP E (fun i ↦ .fractions (b i)))
    (c : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .fractions (rhs (n i) (b i))) := by
  have d : SP E (fun i ↦ .integerVector (fun j ↦ ((b i).den j : ℤ))) := h.snd
  have num : SP E (fun i ↦ .integerVector (b i).num) := h.fst
  have unit : SP E (fun i ↦ .integerVector (1 : Vec ℤ (n i))) :=
    c.vector fun F _ _ ↦ (Run.oneQ F).congr fun i ↦ by simp
  refine (appendProgram (zeroProgram c) (appendProgram num (negProgram num))).both (Q := fun _ _ ↦ True) ?_
  refine (appendProgram unit (appendProgram d d)).congr fun i ↦ ?_
  change Value.integerVector _ = Value.integerVector (fun j ↦ ((rhs (n i) (b i)).den j : ℤ))
  apply congrArg Value.integerVector
  funext j
  cases j using Fin.addCases with
  | left j => simp [rhs]
  | right j => cases j using Fin.addCases <;> simp only [rhs,Fin.append_left,Fin.append_right]

theorem report_code {a z : Ω → Bool} {x d : ∀ i, Fractions (n i)}
    {y : ∀ i, Fractions (n i+(m i+m i))}
    (h : SP E (fun i ↦ report (a i) (z i) (x i) (d i) (.fractions (y i))))
    (num : SP E (fun i ↦ .idx (n i))) (rows : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ report (a i) (z i) (x i) (d i) (.rats (diff (n i) (m i) (y i).val))) := by
  refine h.fst.both (Q := fun _ _ ↦ True) ?_
  apply h.fst.fst.holds.branchOn
  · intro D l
    apply (h.fst.snd.pull l).holds.branchOn
    · intro F r
      have t : SP F (fun i ↦ .pair (.fractions (x i.1.1)) (.fractions (y i.1.1))) :=
        ((h.snd.pull l).pull r).congr fun i ↦ by simp [payload,i.1.2,i.2]
      exact (t.fst.both (diff_code (read t.snd) ((num.pull l).pull r)
        ((rows.pull l).pull r))).congr fun i ↦ by simp [payload,i.1.2,i.2]
    intro F r
    exact ((h.snd.pull l).pull r).congr fun i ↦ by simp [payload,i.1.2,i.2]
  intro D l
  have t : SP D (fun i ↦ .fractions (y i.1)) :=
    (h.snd.pull l).congr fun i ↦ by simp [payload,i.2]
  exact (diff_code (read t) (num.pull l) (rows.pull l)).congr fun i ↦ by simp [payload,i.2]

theorem standard_code {A : ∀ i, Mat ℤ (m i) (n i)}
    {b : ∀ i, Fractions (m i)} {c : ∀ i, Fractions (n i)}
    {solver : LPSolver} (ok : LPCorrect solver) (prog : LPProgram.{0} solver)
    (arg : SP E (fun i ↦ input (A i) (b i) (c i))) :
    ∃ y, SP E y ∧ ∀ i, Standard (A i) (b i).val (c i).val (y i) := by
  have h : SP E (fun i ↦ .mat (overQ (A i))) := arg.fst
  have v : SP E (fun i ↦ .fractions (c i)) := arg.snd.snd
  have a : SP E (fun i ↦ .integerMatrix (A i)ᵀ) := v.fst.len.vec fun _ l j ↦ (h.pull l).matrixColumn j
  have r := resultProgram prog (dualProgram a h.len)
    (rhs_code (b := b) arg.snd.fst v.fst.len) v
  choose f z x d y e t using fun i ↦ recover (c := c i)
    (correct ok (dual (A i)ᵀ) (rhs (n i) (b i)) (c i))
  exact ⟨_,report_code (r.congr e) v.fst.len h.len,t⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Certifying
