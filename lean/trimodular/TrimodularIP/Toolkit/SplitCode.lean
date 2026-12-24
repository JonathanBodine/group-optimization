import TrimodularIP.Toolkit.SplitStep

/-! # Computing the mark equations and extracting one largest part -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Toolkit

open Matrix Finset Function Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ i, Mat ℤ (m i) (n i)} {a b : ∀ i, Vec ℤ (m i)}
  {l u c z : ∀ i, Vec ℤ (n i)}

open Representatives Sites Circuits RepresentativeCode
variable {p k : Ω → ℕ} {S U : ∀ i, Finset (Fin (n i))}

theorem indicatorProgram (hs : SP E (fun i ↦ .mask (S i))) :
    SP E (fun i ↦ .integerVector (indicator (S i))) := by
  refine hs.len.vector fun D t hj ↦ ?_
  exact (((hs.pull t).mem hj).iteQ (Run.oneQ D) (Run.zeroQ D)).congr fun i ↦ by
    simp [indicator]

theorem markedProgram (hz : SP E (fun i ↦ .integerVector (z i))) :
    SP E (fun i ↦ .mask (marked (z i))) := by
  refine hz.len.mask fun D t hj ↦ ?_
  exact (((hz.pull t).entry hj).eqQ (Run.oneQ D)).iff fun _ ↦ by simp [marked]

theorem testsProgram (hA : SP E (fun i ↦ .integerMatrix (A i)))
    (hn : SP E (fun i ↦ .idx (n i))) (ht : ∀ i, (A i).IsTotallyUnimodular) :
    SP E (fun i ↦ .integerMatrix (tests (ht i))) := by
  have h := Resign.projectProgram (M := fun i ↦ overQ (A i)) hA hn
  have hD := integralCode h hn (fun i ↦ projected_unit (ht i))
  have hq : SP E (fun i ↦ .mat (overQ (integralColumns (projected_unit (ht i))))) := hD
  exact hq.transposed h.matrixRank

theorem targetProgram (H : ∀ i, SplitInput (A i) (S i) (p i))
    (hR : SP E (fun i ↦ .integerMatrix (tests (H i).tu)))
    (hs : SP E (fun i ↦ .mask (S i))) (hp : SP E (fun i ↦ .idx (p i))) :
    SP E (fun i ↦ .integerVector (H i).target) := by
  have hq : SP E (fun i ↦ .mat (overQ (tests (H i).tu))) := hR
  have hv : SP E (fun i ↦ .rats (intVec ℚ (indicator (S i)))) := indicatorProgram hs
  have ht := hq.mulVec hv
  refine hR.len.vector fun D t hj ↦ ?_
  have hne (i : Steps (fun j ↦ (Resign.project (overQ (A j))).rank)) : (p i.1 : ℚ) ≠ 0 :=
    by exact_mod_cast (H i.1).pos.ne'
  refine (((ht.pull t).entry hj).divQ (hp.castQ.pull t) hne).congr fun i ↦ ?_
  rw [← castVec,(H i.1).target_eq]
  simp only [intVec,Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast]
  rw [mul_div_cancel_left₀ _ (hne i)]

theorem partProgram (H : ∀ i, SplitInput (A i) (S i) (p i))
    (hR : SP E (fun i ↦ .integerMatrix (tests (H i).tu)))
    (ht : SP E (fun i ↦ .integerVector (H i).target))
    (hu : SP E (fun i ↦ .mask (U i)))
    (he : ∀ i, Balance (A i) (S i) (p i) (k i) (U i)) (hk : ∀ i, 0 < k i) :
    SP E (fun i ↦ .mask ((H i).part (he i) (hk i))) := by
  have h := indicatorProgram hu
  exact markedProgram (boxProgram hR ht ht (zeroProgram hu.len) h h
    (fun i ↦ tests_tu (H i).tu) (fun i ↦ (H i).feasible (he i) (hk i)))

end GroupOptimization.TrimodularIP.Toolkit
