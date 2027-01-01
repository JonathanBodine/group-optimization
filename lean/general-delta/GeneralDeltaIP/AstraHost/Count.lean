import GeneralDeltaIP.AstraHost.Orbit

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Accounting for a bounded number of rounds -/

namespace Round

variable {m : ℕ} (r : Round m)

set_option maxHeartbeats 60000 in
theorem bound (i) :
    (r.iter i).C.p + (r.iter i).C.d = r.C.p + r.C.d ∧
    (r.iter i).C.n ≤ r.C.n + 2*i ∧ (r.iter i).C.t ≤ r.C.t + i ∧
    r.C.e ≤ (r.iter i).C.e ∧ (r.iter i).C.e ≤ r.C.e + i * (r.C.n + 2*i) := by
  induction i with
  | zero => simp [iter]
  | succ i ih =>
    obtain ⟨_,a,b,c,g,f⟩ := (r.iter i).shrinks
    rw [iter]
    have ax := a.trans (Nat.add_le_add ih.2.1 (le_refl 2))
    have fx := f.trans (Nat.add_le_add ih.2.2.1 (le_refl 1))
    refine ⟨b.trans ih.1,?_,?_,ih.2.2.2.1.trans c,g.trans ?_⟩
    · rw [Nat.mul_succ,← Nat.add_assoc]
      exact ax
    · rw [← Nat.add_assoc]
      exact fx
    rw [Nat.succ_mul i,← Nat.add_assoc]
    have add : r.C.n+2*i ≤ r.C.n+2*(i+1) :=
      Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ _))
    exact Nat.add_le_add (ih.2.2.2.2.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left i add)))
      (ih.2.1.trans add)

set_option maxHeartbeats 60000 in
theorem retained (i) (x : Fin r.C.e → ℚ) (ξ) :
    (r.iter i).C.rel (fill (r.iter i).C.e x) ξ ↔ r.C.rel x ξ := by
  induction i with
  | zero => rw [iter,fill_self]
  | succ i h =>
    rw [iter]
    exact ((r.iter i).preserve x (r.bound i).2.2.2.1 ξ).trans h

end Round

end GroupOptimization.GeneralDeltaIP.Astra.Host
