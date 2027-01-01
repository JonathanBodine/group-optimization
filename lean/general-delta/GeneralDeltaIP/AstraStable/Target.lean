import GeneralDeltaChallenges.AstraLists
import GeneralDeltaIP.Paper6.PackingSolve
import GeneralDeltaIP.Paper1.ReadPoint

/-! # Checking one candidate using a finite addition table -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.StableSets

open scoped Classical

open Finset PolyHit

open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable Paper.S6

namespace Target

open GroupConstrainedIP.Certificates TrimodularIP.Program

variable {n b : ℕ} (T : Target n b)

theorem uses (i) : Uses (T.R i) (T.term i) := by
  intro X Y e
  have t : T.onRow X i ↔ T.onRow Y i :=
    ⟨fun u j h ↦ (e j h).symm.trans (u j h),fun u j h ↦ (e j h).trans (u j h)⟩
  simp only [term,t]

def flag (X : Finset (Fin n)) : Fin b → ℤ :=
  fun i ↦ if T.onRow X i then 1 else 0

theorem test (X : Finset (Fin n)) :
    IP.evaluate T.L.γ (T.flag X) = T.L.r ↔ T.hit X := by
  simp only [hit,IP.evaluate,flag,term,ite_smul,one_zsmul,zero_zsmul]

variable {Ω : Type} {E : Env Ω} {N B : Ω → ℕ} {D : ∀ i, Target (N i) (B i)}
    {X : ∀ i, Finset (Fin (N i))} {W : ∀ i, Fin (N i) → ℤ}
    {L : ∀ i, List (Finset (Fin (N i)))}

theorem readBit {j : ∀ i, Fin (N i)}
    (x : SP E (fun i ↦ (Numbering.fin (N i)).bits (X i)))
    (a : SP E (fun i ↦ .idx (j i).val)) : SP E (fun i ↦ .bit (decide (j i ∈ X i))) := by
  refine (x.get (i := j) a).congr fun i ↦ ?_
  apply congrArg Value.bit
  exact congrArg (@decide (j i ∈ X i)) (Subsingleton.elim _ _)

theorem flagCode (a : SP E (fun i ↦ (D i).data))
    (x : SP E (fun i ↦ (Numbering.fin (N i)).bits (X i))) :
    SP E (fun i ↦ .integerVector ((D i).flag (X i))) := by
  refine a.snd.len.vector fun F l j ↦ ?_
  have h := (a.snd.pull l).get (i := fun i ↦ i.2) j
  have v : SP F fun i ↦ .bit (decide ((D i.1).onRow (X i.1) i.2)) := by
    refine (h.fst.len.all (R := fun (i : Steps B) t ↦ t ∈ (D i.1).R i.2 →
      (t ∈ X i.1 ↔ t ∈ (D i.1).Y i.2)) ?_).iff fun _ ↦ Iff.rfl
    intro _ r t
    have z := readBit (j := fun i ↦ i.2) (x.pull (r.trans l)) t
    have u := readBit (j := fun i ↦ i.2) (h.snd.pull r) t
    exact ((readBit (j := fun i ↦ i.2) (h.fst.pull r) t).imp
      ((z.imp u).conj (u.imp z))).iff fun _ ↦ by simp only [iff_iff_implies_and_implies]
  refine (v.ite (.oneQ F) (.zeroQ F)).congr fun i ↦ ?_
  by_cases e : (D i.1).onRow (X i.1) i.2 <;> simp [flag,e]

theorem testCode (hs : ∀ i, E.oracle i = silent)
    (a : SP E (fun i ↦ (D i).data))
    (x : SP E (fun i ↦ (Numbering.fin (N i)).bits (X i))) :
    ISP E (fun i ↦ .bit (decide ((D i).hit (X i)))) := by
  have z := flagCode (D := D) (X := X) a x
  refine (a.fst.evaluateZ (x := fun i ↦ (D i).flag (X i)) z hs).share hs fun _ l t ↦ ?_
  refine (t.eq (a.fst.snd.snd.pull l)).iff ?_ |>.integer (l.silent hs)
  intro i
  simp only [Fin.val_inj,id_eq,Equiv.apply_eq_iff_eq,test]

def grade (w : Fin n → ℤ) (Y : Finset (Fin n)) := ∑ i ∈ Y, w i

theorem gradeCode (a : SP E (fun i ↦ .integerVector (W i)))
    (x : SP E (fun i ↦ (Numbering.fin (N i)).bits (X i))) :
    SP E (fun i ↦ .rat (grade (W i) (X i))) := by
  have q := a.len.sumQ (x := fun i j ↦ if j ∈ X i then (W i j:ℚ) else 0) fun F l j ↦ by
    have t := readBit (j := fun i ↦ i.2) (x.pull l) j
    refine (t.ite ((a.pull l).entry j) (Run.zeroQ F)).congr fun i ↦ ?_
    split <;> rfl
  exact q.congr fun _ ↦ by simp [grade]

end Target

end GroupOptimization.GeneralDeltaIP.Astra.StableSets
