import GeneralDeltaIP.DivideSpace.Transport

/-! # Extending an odd potential by one intermediate height -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

namespace DivideSpace

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}
variable {i : Fin N}

theorem core_divide (given : D.Core B) (out : i ∉ B) : (D.divide i).Core (core B i) := by
  intro j hj
  rw [mem_core] at hj
  cases j using Fin.cases with
  | zero => exact (out hj).elim
  | succ j =>
    rw [copy_tail] at hj
    have ne : j ≠ i := fun eq ↦ out (eq ▸ hj)
    simp [Wiring.divide,ne,(given j hj).1,(given j hj).2]

theorem sum_divide (D : Wiring V N) (i : Fin N) (z : V ⊕ Bool → ℝ)
    (odd : (D.divide i).Odd z) :
    ∃ p, D.Odd p ∧ merge i ((D.divide i).read z) = D.read p := by
  refine ⟨z ∘ Sum.inl,fun v ↦ odd (.inl v),?_⟩
  funext j
  by_cases eq : j = i
  · subst j
    simp [merge,Wiring.divide,Wiring.read]
  simp [merge,Wiring.divide,Wiring.read,eq]

theorem extend_divide (out : i ∉ B) (x : Fin (N+1) → ℝ) (p : V → ℝ) (odd : D.Odd p)
    (read : ∀ j, j ∉ B → merge i x j = D.read p j) :
    ∃ z, (D.divide i).Odd z ∧ ∀ j, j ∉ core B i → x j = (D.divide i).read z j := by
  let t := x 0 + p (D.src i)
  let z := Sum.elim p (fun b : Bool ↦ if b then t else -t)
  have hz : (D.divide i).Odd z := by
    rintro (v|b)
    · exact odd v
    cases b <;> simp [z,Wiring.divide]
  refine ⟨z,hz,?_⟩
  intro j hj
  rw [mem_core] at hj
  cases j using Fin.cases with
  | zero => simp [Wiring.divide,Wiring.read,z,t]
  | succ j =>
    rw [copy_tail] at hj
    by_cases eq : j = i
    · subst j
      have val := read i out
      simp [merge,Wiring.read] at val
      simp [Wiring.divide,Wiring.read,z,t]
      linarith
    simpa [merge,Wiring.read,Wiring.divide,eq,z] using read j hj

end DivideSpace

theorem divideSpace : DivideSpace := by
  intro V N h D T B rep i out
  exact DivideSpace.transport rep i (DivideSpace.core_divide rep.1 out)
    (DivideSpace.sum_divide D i) (DivideSpace.extend_divide out)

end GroupOptimization.GeneralDeltaIP.Gain
