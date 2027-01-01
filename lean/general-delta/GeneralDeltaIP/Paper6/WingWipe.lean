import GeneralDeltaIP.Paper6.WingChart
import GroupOptimization.Tape.Tables

/-! # Clearing a row at the chosen pivot using field arithmetic -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing

open Matrix Function Polyhedra Binary PortMap PortMinor PortSign Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open PathTest (points)
open scoped Classical

variable {n p v : ℕ} {T : Mat ℤ p n} {a b : Fin n → ℤ} {I : Fin p → Fin n}
  {u w : Fin 3 → Fin (v+1)}

variable {Ω : Type} {E : Env Ω} {N P V : Ω → ℕ} {A : ∀ i, Mat ℤ (P i) (N i)}
  {r s : ∀ i, Fin (N i) → ℤ} {J : ∀ i, Fin (P i) → Fin (N i)}
  {U W : ∀ i, Fin 3 → Fin (V i + 1)}

theorem wipeCode (chart : SP E (fun i ↦ .integerMatrix (normT (A i) (J i))))
    (pivot : SP E (fun i ↦ points (J i))) (row : SP E (fun i ↦ .integerVector (r i))) :
    SP E (fun i ↦ .integerVector (wipe (A i) (J i) (r i))) := by
  refine row.len.vector fun F l j ↦ ?_
  let term := fun (i : Steps N) (k : Fin (P i.1)) ↦
    (r i.1 (J i.1 k) : ℚ) * (normT (A i.1) (J i.1) k i.2 : ℚ)
  have sum : SP F (fun i ↦ .rat (∑ k, term i k)) := by
    refine (pivot.len.pull l).sumQ fun _ t k ↦ ?_
    have key := (pivot.pull (t.trans l)).get (i := fun i ↦ i.2) k
    have mat := (chart.pull (t.trans l)).get (i := fun i ↦ i.2) k
    exact ((row.pull (t.trans l)).entry (j := fun i ↦ J i.1.1 i.2) key).mulQ (mat.entry (j.pull t))
  refine (((row.pull l).entry j).subQ sum).congr fun i ↦ ?_
  simp [term,wipe,vecMul,dotProduct]

theorem zeroCode (row : SP E (fun i ↦ .integerVector (r i))) :
    SP E (fun i ↦ .bit (decide (r i = 0))) := by
  have check := row.len.all (R := fun i j ↦ r i j = 0) fun F l j ↦
    (((row.pull l).entry j).eqQ (Run.zeroQ F)).iff fun _ ↦ by norm_cast
  exact check.iff fun _ ↦ funext_iff.symm

theorem named (data : SP E (fun i ↦ points (U i))) (k : Fin 3) :
    SP E (fun i ↦ .idx (U i k).val) := data.get (i := fun _ ↦ k) (Run.const E k.val)

theorem twoCode (a : SP E (fun i ↦ .integerVector (r i)))
    (b : SP E (fun i ↦ .integerVector (s i)))
    {x y z : ∀ i, Fin (V i + 1)}
    (l : SP E (fun i ↦ .idx (x i).val)) (m : SP E (fun i ↦ .idx (y i).val))
    (h : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ payload (Matrix.of ![r i,s i]) ![x i,y i,z i]) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine Run.fixedVector fun j ↦ ?_
    fin_cases j
    · exact a
    exact b
  refine Run.fixedVector fun j ↦ ?_
  fin_cases j
  · exact l
  · exact m
  exact h

theorem oneCode (a : SP E (fun i ↦ .integerVector (r i)))
    {x y : ∀ i, Fin (V i + 1)}
    (l : SP E (fun i ↦ .idx (x i).val)) (m : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ payload (Matrix.of ![r i]) ![x i,y i]) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · refine Run.fixedVector fun j ↦ ?_
    fin_cases j
    exact a
  refine Run.fixedVector fun j ↦ ?_
  fin_cases j
  · exact l
  exact m

theorem noneCode (N : Ω → ℕ) {x : ∀ i, Fin (V i + 1)} (l : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ payload (0 : Mat ℤ 0 (N i)) ![x i]) := by
  refine Run.both (P := fun _ _ ↦ True) (Q := fun _ _ ↦ True) ?_ ?_
  · exact Run.fixedVector fun j ↦ Fin.elim0 j
  refine Run.fixedVector fun j ↦ ?_
  fin_cases j
  exact l

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Wing
