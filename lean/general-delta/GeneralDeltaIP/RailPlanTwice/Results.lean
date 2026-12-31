import GeneralDeltaChallenges.RailPlanGaps
import GeneralDeltaIP.SquareTestFaces.Results

/-! # Two occurrences of the same change give an ordered stripe -/

namespace GroupOptimization.GeneralDeltaIP.RailPlan

open Relations Records SquareTest Function

private theorem consecutive {n : ℕ} (g : Gap n) :
    (tip g true).val = (tip g false).val + 1 := by
  simp [tip,(rimLabels.2 _ _).2.2,Nat.add_assoc]

private theorem strictThree {n : ℕ} (f : Fin 3 → Rim n)
    (left : f 0 < f 1) (right : f 1 < f 2) : StrictMono f := by
  intro i j lt
  fin_cases i <;> fin_cases j <;>
    first | exact left | exact right | exact left.trans right | exact ((by decide : ¬ _) lt).elim

theorem twice : Twice := by
  intro n g r dis ne
  have step (i : Fin 2) : tip (g i) false < tip (g i) true := by
    exact Fin.lt_def.mpr ((Nat.lt_succ_self _).trans_eq (consecutive (g i)).symm)
  have ordered : ∃ i j : Fin 2, tip (g i) true < tip (g j) false := by
    have l := consecutive (g 0)
    have u := consecutive (g 1)
    have ff := mt Fin.ext (dis false false)
    have ft := mt Fin.ext (dis false true)
    have tf := mt Fin.ext (dis true false)
    by_cases first : (tip (g 0) true).val < (tip (g 1) false).val
    · exact ⟨0,1,first⟩
    exact ⟨1,0,Fin.lt_def.mpr (by omega)⟩
  obtain ⟨i,j,between⟩ := ordered
  have casesBit : ∀ x y : ZMod 2, x ≠ y → (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by decide
  rcases casesBit _ _ ne with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨![(i,false),(i,true),(j,false)], strictThree _ (step i) between, ?_⟩
    intro k
    fin_cases k
    · exact a
    · exact b
    · exact a
  · refine ⟨![(i,true),(j,false),(j,true)], strictThree _ between (step j), ?_⟩
    intro k
    fin_cases k
    · exact b
    · exact a
    · exact b

theorem unequal : Unequal := by
  intro n T a D L g pos tied change
  let f : Fin 2 → Fin 4 := fun i ↦ ⟨i.val,by omega⟩
  have dis (x y) : tip (g (f 0) a) x ≠ tip (g (f 1) a) y :=
    pos.apart (f 0) (f 1) (by decide) (a,x) (a,y)
  have ne : L (a,false) ≠ L (a,true) := by
    intro eq
    exact change (by rw [derivativeAt,eq,CharTwo.add_self_eq_zero])
  obtain ⟨u,ordered,values⟩ := twice (fun i ↦ g (f i) a) (fun b ↦ L (a,b)) dis ne
  let plan : Lower 0 :=
    ⟨fun _ ↦ (2,()),{(2,())},Fin.elim0,Fin.elim0,
      fun i ↦ (f (u i).1,(a,(u i).2)),fun z j ↦ if j = (2,()) then z () else 0⟩
  refine ⟨plan,⟨fun i ↦ tied _,fun i ↦ i.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0,
    fun i ↦ i.elim0⟩,ordered,⟨fun i ↦ i.elim0,?_,?_,?_,?_,?_⟩⟩
  · funext j
    simp [plan]
  · intro z
    exact ⟨fun j out ↦ ite_eq_right out,fun i ↦ i.elim0⟩
  · intro z
    funext j
    cases j
    rfl
  · intro x fitsX
    funext j
    by_cases eq : j = (2,())
    · subst j
      rfl
    simp [plan, eq, fitsX.1 j eq]
  · intro z i
    have lt : f (u i).1 < 2 := (u i).1.isLt
    have read : entry (fun _ : Unit ↦ D) (fun _ ↦ L) (2,()) (plan.target i) = bits i := by
      simp [plan,entry,not_lt.mpr lt.le,lt.ne',values i]
    have stripeVal : z () * bits i = stripe z i := by
      fin_cases i <;> simp [bits,stripe]
    rw [signal, Finset.sum_eq_single_of_mem (2,()) (Finset.mem_univ _)]
    · rw [read]
      exact stripeVal
    intro j _ nj
    simp [plan,nj]

end GroupOptimization.GeneralDeltaIP.RailPlan
