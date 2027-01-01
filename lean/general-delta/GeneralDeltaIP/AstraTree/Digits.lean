import GeneralDeltaIP.AstraTree.Equations

/-! # Uniform enumeration of all at most k readings over a variable alphabet -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Shore

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {b k r : ℕ}

def digits (b : ℕ) : (k : ℕ) → Fin (b^k) → Vec ℤ k
  | 0,_ => 0
  | k+1,i => Fin.cons ((finProdFinEquiv.symm i).2.val : ℤ) (digits b k (finProdFinEquiv.symm i).1)

theorem exhaust (z : Fin k → Fin b) :
    ∃ i, ∀ j, digits b k i j = ((z j).val : ℤ) := by
  induction k with
  | zero => exact ⟨⟨0,by simp⟩,fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨i,e⟩ := ih fun j ↦ z j.succ
    refine ⟨finProdFinEquiv (i,z 0), fun j ↦ ?_⟩
    cases j using Fin.cases <;> simp [digits,e]

def prefixDigits (h : r ≤ k) (i : Fin (b^k)) : Vec ℤ r :=
  fun j ↦ digits b k i (Fin.castLE h j)

theorem completeDigits (h : r ≤ k) (pos : 0 < b) (z : Fin r → Fin b) :
    ∃ i : Fin (b^k), ∀ j, prefixDigits h i j = ((z j).val : ℤ) := by
  obtain ⟨i,t⟩ := exhaust (k := k) (fun j ↦ if hj : j.val < r then z ⟨j.val,hj⟩ else ⟨0,pos⟩)
  exact ⟨i,fun j ↦ by simp [prefixDigits,t]⟩

variable {Ω : Type*} {E : Env Ω} {B R : Ω → ℕ}

theorem power (k : ℕ) (b : SP E (fun i ↦ .idx (B i))) :
    SP E (fun i ↦ .idx (B i ^ k)) := by
  induction k with
  | zero => exact Run.one E
  | succ k ih => exact ih.mul b

theorem digitCode (k : ℕ) (b : SP E (fun i ↦ .idx (B i))) {j : ∀ i, Fin (B i ^ k)}
    (c : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .integerVector (digits (B i) k (j i))) := by
  induction k with
  | zero => refine (Run.zero E).vector (fun D _ _ ↦ (Run.zeroQ D).congr (fun i ↦ Fin.elim0 i.2))
  | succ k ih =>
    have l := power k b
    have f := b.unpackVertex (j := j) l c
    have v := ih (j := fun i ↦ (finProdFinEquiv.symm (j i)).1) (l.gridRow b c)
    refine (f.castQ.consQ v).congr fun i ↦ congrArg Value.rats (funext fun p ↦ ?_)
    cases p using Fin.cases <;> simp [digits]

theorem prefixCode (k : ℕ) (q : ∀ i, R i ≤ k)
    (r : SP E (fun i ↦ .idx (R i))) (b : SP E (fun i ↦ .idx (B i))) {j : ∀ i, Fin (B i ^ k)}
    (c : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .integerVector (prefixDigits (q i) (j i))) := by
  have d := digitCode k b (j := j) c
  refine r.vector fun D l p ↦ ?_
  exact (d.pull l).entry (j := fun i : Steps R ↦ ⟨i.2.val,i.2.isLt.trans_le (q i.1)⟩) p

end GroupOptimization.GeneralDeltaIP.Astra.Shore
