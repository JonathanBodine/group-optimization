import GeneralDeltaChallenges.FacesIndex

/-! # The two portions of the enlarged cyclic order -/

namespace GroupOptimization.GeneralDeltaIP.Faces

open Rural

theorem positions : Positions := by
  intro m n
  refine ⟨?_,?_,?_⟩
  · intro F s t
    constructor
    · intro i
      simp [concat,first]
    intro j
    cases j using Fin.cases <;> simp [concat,rest,Fin.tail]
  · intro x
    cases x using Fin.addCases with
    | left i =>
      cases i using Fin.lastCases with
      | last => exact Or.inr ⟨0,rfl⟩
      | cast i => exact Or.inl ⟨i,rfl⟩
    | right i => exact Or.inr ⟨i.succ,by simp [rest]⟩
  intro f
  rw [Fin.sum_univ_add,Fin.sum_univ_castSucc (fun i : Fin (m+2) ↦ f (i.castAdd n)),
    Fin.sum_univ_succ (fun j : Fin (n+1) ↦ f (rest m j))]
  simp only [first,rest,Fin.cons_succ,Fin.cons_zero,add_assoc]

private theorem step {n : ℕ} (x y : Fin n) (eq : x.val + 1 = y.val) :
    finRotate n x = y := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    let i : Fin n := ⟨x.val,by omega⟩
    rw [show x = i.castSucc from Fin.ext rfl,show y = i.succ from Fin.ext eq.symm]
    simp

private theorem wrap {n : ℕ} (x y : Fin n) (last : x.val + 1 = n) (zero : y.val = 0) :
    finRotate n x = y := by
  cases n with
  | zero => exact Fin.elim0 x
  | succ n =>
    rw [show x = Fin.last n from Fin.ext (Nat.succ.inj last),show y = 0 from Fin.ext zero]
    simp

private theorem rest_val (m : ℕ) {n : ℕ} (j : Fin (n+1)) : (rest m j).val = m+1+j.val := by
  cases j using Fin.cases <;> simp [rest]
  omega

theorem ends : Ends := by
  intro V m n p w u r
  constructor
  · intro i
    rw [step (first n i) (i.succ.castAdd n) rfl]
    exact ⟨Fin.append_left ..,Fin.append_left ..⟩
  intro j
  constructor
  · cases j using Fin.cases <;> simp [rest,u,r,ring]
  cases j using Fin.lastCases with
  | last =>
    rw [wrap (rest m (Fin.last n)) ((0 : Fin (m+2)).castAdd n)
          (by rw [rest_val,Fin.val_last]; omega) rfl,
        wrap (Fin.last n).succ (0 : Fin (n+2)) rfl rfl]
    exact Fin.append_left ..
  | cast j =>
    rw [step (rest m j.castSucc) (j.natAdd (m+2))
          (by rw [rest_val,Fin.val_castSucc,Fin.val_natAdd]; omega),
        step j.castSucc.succ j.succ.succ rfl]
    simp [u,r,ring]

end GroupOptimization.GeneralDeltaIP.Faces
