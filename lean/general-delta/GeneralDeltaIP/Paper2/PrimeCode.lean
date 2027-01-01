import GeneralDeltaIP.Paper2.PrimeSteps
import GeneralDeltaIP.OddCompute.Results
import GeneralDeltaIP.FiberCode.Iterate
import GroupOptimization.GroupConstrainedIP.Lemmas.Normalization.RowDiv
import GroupOptimization.LP.Product
import GroupOptimization.RAM.Determinant

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart

open Finset Matrix Module Cap Saturation GroupConstrainedIP GroupSFM GroupSFM.Machine
open OddPivot Function
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n p : Ω → ℕ}
    {H : ∀ u, Matrix (Fin (r u)) (Fin (n u)) ℤ}
    {I : ∀ u, Fin (r u) → Fin (n u)}

theorem det_code (data : SP E (fun u ↦ Value.integerMatrix (H u)))
    (keys : SP E (fun u ↦ indices (I u))) :
    SP E (fun u ↦ .rat ((H u).submatrix id (I u)).det) := by
  have d : SP E (fun u ↦ .mat (overQ (H u))) := data
  exact (d.pickColumns keys).determinant.congr fun u ↦ by rw [Int.cast_det]; rfl

theorem update_code {i : ∀ u, Fin (r u)} {j : ∀ u, Fin (n u)}
    (keys : SP E (fun u ↦ indices (I u)))
    (a : SP E (fun u ↦ .idx (i u).val)) (b : SP E (fun u ↦ .idx (j u).val)) :
    SP E (fun u ↦ indices (update (I u) (i u) (j u))) := by
  refine keys.len.vec fun _ l k ↦ ?_
  have old := (keys.pull l).get (i := fun u ↦ u.2) k
  exact ((k.eq (a.pull l)).ite (b.pull l) old).congr fun u ↦ by
    simp only [Function.update_apply,Fin.val_inj]
    split <;> rfl

theorem powers {a b : Ω → ℤ} {m : Ω → ℕ}
    (hs : ∀ u, E.oracle u = silent) (prime : SP E (fun u ↦ .rat (p u)))
    (count : SP E (fun u ↦ .idx (m u)))
    (ha : SP E (fun u ↦ .rat (a u))) (hb : SP E (fun u ↦ .rat (b u))) :
    ISP E (fun u ↦ .bit (decide (∃ k : Fin (m u),
      ((p u ^ k.val : ℕ) : ℤ) ∣ a u ∧ ¬ ((p u ^ k.val : ℕ) : ℤ) ∣ b u))) := by
  let d (u : Ω) (k : Fin (m u)) := ((p u ^ k.val : ℕ) : ℤ)
  let bits (u : Ω) (k : Fin (m u)) :=
    Value.pair (.bit (decide (d u k ∣ a u))) (.bit (decide (d u k ∣ b u)))
  have table : ISP E (fun u ↦ .vec (m u) (bits u)) := by
    refine (count.integer hs).vec fun F l k ↦ ?_
    have pow : SP F (fun u ↦ .rat (d u.1 u.2)) :=
      ((prime.pull l).powQ k).congr fun u ↦ by simp [d]
    exact (ISP.dividesZ (l.silent hs) pow (ha.pull l)).pair
      (ISP.dividesZ (l.silent hs) pow (hb.pull l))
  refine table.share hs fun _ l v ↦ Run.integer ?_ (l.silent hs)
  refine v.len.any fun F k j ↦ ?_
  have pair := (v.pull k).get (i := fun u ↦ u.2) j
  exact (pair.fst.and pair.snd.not).congr fun _ ↦ by simp [d]

end GroupOptimization.GeneralDeltaIP.Paper.S2.PrimeChart
