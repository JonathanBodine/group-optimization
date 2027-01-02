import TrimodularIP.Toolkit.Step

/-! # Machine realization of the maximal conforming step -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

variable {q : ∀ i, Vec ℤ (n i)}

theorem extractProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hz : SP E (fun i ↦ .integerVector (z i)))
    (ht : ∀ i, (A i).IsTotallyUnimodular) (he : ∀ i, A i *ᵥ z i = 0) :
    SP E (fun i ↦ .integerVector (extract (ht i) (he i))) := by
  refine (nonzeroProgram hz).branchOn ?_ ?_
  · intro D t
    have hp := positionProgram (hz.pull t) (fun i ↦ i.property)
    exact (atPositionProgram (hA.pull t) (hz.pull t) hp (fun i ↦ ht i.val)
      (fun i ↦ he i.val) (fun i ↦ pick_spec (Circuits.exists_coord i.property))).congr
      fun i ↦ by simp [extract,i.property]
  · intro D t
    exact (zeroProgram (hz.pull t).len).congr fun i ↦ by simp [extract,i.property]

theorem absProgram {v : Ω → ℤ} (h : SP E (fun i ↦ .rat (v i))) :
    SP E (fun i ↦ .rat (|v i|:ℤ)) := by
  exact (((Run.zeroQ E).leQ h).iteQ h h.negQ).congr fun i ↦ by
    by_cases h : 0 ≤ v i
    · simp [h,abs_of_nonneg h]
    · simp [h,abs_of_neg (lt_of_not_ge h)]

theorem firstProgram (hz : SP E (fun i ↦ .integerVector (z i)))
    (hq : SP E (fun i ↦ .integerVector (q i))) (hn : ∀ i, q i ≠ 0) :
    SP E (fun i ↦ .idx (pick (first_exists (z i) (hn i))).val) := by
  refine hz.len.selectIndex (fun i ↦ first_exists (z i) (hn i)) fun D t hj ↦ ?_
  have ne : SP D (fun i ↦ .bit (decide (q i.1 i.2 ≠ 0))) :=
    (((hq.pull t).entry hj).eqQ (Run.zeroQ D)).neg.iff fun _ ↦ by simp
  have h := absProgram (v := fun i : Steps n ↦ z i.1 i.2) ((hz.pull t).entry hj)
  refine (ne.conj ((hz.pull t).len.all (R := fun i j ↦ q i.1 j ≠ 0 →
    |z i.1 i.2| ≤ |z i.1 j|) ?_)).iff fun _ ↦ Iff.rfl
  intro F f hk
  have v := absProgram (v := fun i : Steps (fun j : Steps n ↦ n j.1) ↦ z i.1.1 i.2) ((hz.pull (f.trans t)).entry hk)
  have hne := (((hq.pull (f.trans t)).entry hk).eqQ (Run.zeroQ F)).neg
  exact (hne.imp ((h.pull f).leQ v)).iff fun _ ↦ by norm_cast

theorem amountProgram (hz : SP E (fun i ↦ .integerVector (z i)))
    (hq : SP E (fun i ↦ .integerVector (q i))) :
    SP E (fun i ↦ .rat (amount (z i) (q i))) := by
  refine (nonzeroProgram hq).branchOn ?_ ?_
  · intro D t
    have hh := firstProgram (hz.pull t) (hq.pull t) (fun i ↦ i.property)
    exact (absProgram ((hz.pull t).entry hh)).congr fun i ↦ by rw [amount,dite_eq_left i.property]
  · intro D t
    exact (Run.zeroQ D).congr fun i ↦ by simp [amount,i.property]

theorem afterProgram (hz : SP E (fun i ↦ .integerVector (z i)))
    (hq : SP E (fun i ↦ .integerVector (q i))) :
    SP E (fun i ↦ .integerVector (after (z i) (q i))) := by
  have ha := amountProgram hz hq
  refine hz.len.vector fun D t hj ↦ ?_
  exact (((hz.pull t).entry hj).subQ ((ha.pull t).mulQ ((hq.pull t).entry hj))).congr
    fun i ↦ by simp [after]

end GroupOptimization.TrimodularIP.Toolkit
