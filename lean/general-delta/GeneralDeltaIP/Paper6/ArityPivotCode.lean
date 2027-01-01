import GeneralDeltaIP.Paper6.ArityPivots

/-! # Reading the identity block and complementary order in polynomial time -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit

open Finset Matrix Function Polyhedra Binary PortMinor Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {p k n d v : Ω → ℕ}
  {T : ∀ i, Mat ℤ (p i) (n i)} {A : ∀ i, Mat ℤ (d i) (n i)}
  {U : ∀ i, Wing (v i) (n i)}

theorem identityCode {a b : ∀ i, Fin (n i)}
    (x : SP E (fun i ↦ .idx (a i).val)) (y : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ .rat (if a i = b i then 1 else 0)) :=
  ((x.eqFin y).ite (Run.oneQ E) (Run.zeroQ E)).congr fun _ ↦
    (apply_ite Value.rat _ (1 : ℚ) 0).symm

theorem checkCode {a : ∀ i, Fin (U i).p} {j : ∀ i, Fin (n i)}
    (input : SP E (fun i ↦ (U i).data)) (row : SP E (fun i ↦ .idx (a i).val))
    (col : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide (usable (U i) (a i) (j i)))) := by
  have t := input.fst
  have u := input.snd.fst
  have first := t.len.all (R := fun i b ↦ (U i).T b (j i) = if b = a i then 1 else 0)
    fun _ l b ↦
      ((((t.pull l).get (i := fun i ↦ i.2) b).entry (col.pull l)).eqQ
        (identityCode b (row.pull l))).iff fun i ↦ by split <;> norm_cast
  have second := u.len.all (R := fun i a ↦ (U i).A a (j i) = 0)
    fun F l b ↦
      ((((u.pull l).get (i := fun i ↦ i.2) b).entry (col.pull l)).eqQ (Run.zeroQ F)).iff
        fun i ↦ by norm_cast
  exact (first.conj second).iff fun _ ↦ Iff.rfl

theorem leftCode (valid : ∀ i, (U i).Valid) (input : SP E (fun i ↦ (U i).data))
    (dim : SP E (fun i ↦ .idx (n i))) : SP E (fun i ↦ points (pivot (valid i))) := by
  refine input.fst.len.vec fun _ l j ↦ ?_
  refine (dim.pull l).selectIndex (fun i ↦ some_col (valid i.1) i.2) fun F t k ↦ ?_
  exact checkCode (E := F) (U := fun i ↦ U i.1.1) (a := fun i ↦ i.1.2) (j := fun i ↦ i.2)
    (input.pull (t.trans l)) (j.pull t) k

theorem remaining (valid : ∀ i, (U i).Valid) (input : SP E (fun i ↦ points (pivot (valid i))))
    (dim : SP E (fun i ↦ .idx (n i))) : SP E (fun i ↦ .mask (rest (valid i))) := by
  refine dim.mask fun _ l j ↦ ?_
  refine ((input.len.pull l).all (R := fun i a ↦ pivot (valid i.1) a ≠ i.2) ?_).iff
    fun _ ↦ by simp [rest]
  intro _ t a
  have col := (input.pull (t.trans l)).get (i := fun i ↦ i.2) a
  exact (col.eqFin (j.pull t)).neg

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit
