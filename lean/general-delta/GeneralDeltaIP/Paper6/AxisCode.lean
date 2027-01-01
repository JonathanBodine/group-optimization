import GeneralDeltaIP.Paper6.RatioCode

/-! # Computing the signed pivot ray by greedy rows and an integer inverse -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Peel

open Matrix Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {A : ∀ i, Mat ℤ (m i) (n i)}

theorem axisCode {u : ∀ i, Vec ℤ (n i)} (a : ∀ i, (overQ (A i)).rank = n i)
    (h : ∀ i, A i *ᵥ u i ≠ 0) (M : SP E (fun i ↦ .integerMatrix (A i)))
    (x : SP E (fun i ↦ .integerVector (u i))) :
    SP E (fun i ↦ .integerVector (axis (a i) (u i) (h i))) := by
  have y := M.matrixVecZ x
  have z : SP E (fun i ↦ .mask (zeros (A i) (u i))) := by
    unfold Value.mask
    refine M.len.vec fun F l j ↦ ?_
    exact ((entryCode (y.pull l) j).eqQ (Run.zeroQ F)).iff fun _ ↦ by simp [zeros]
  have rows := M.greedyOrder z a
  have sq : SP E (fun i ↦ .integerMatrix (square (a i) (u i))) := M.pickRows rows
  have b := sq.matrixVecZ x
  let j := fun i ↦ pick (active (a i) (u i) (h i))
  have p : SP E (fun i ↦ .idx (j i).val) := by
    refine x.len.selectIndex (fun i ↦ active (a i) (u i) (h i)) fun F r k ↦ ?_
    exact (((entryCode (b.pull r) k).eqQ (Run.zeroQ F)).neg).iff fun _ ↦ by simp
  have inv := sq.integerInverse (fun i ↦ IP.Lattice.Inverse.ofDet (nonsingular (a i) (u i)))
  have w : SP E (fun i ↦ .integerVector (dir (a i) (u i) (j i))) := inv.snd.matrixColumn p
  have pos : SP E (fun i ↦ .bit (decide (0 < (square (a i) (u i) *ᵥ u i) (j i)))) :=
    ((entryCode b p).leQ (Run.zeroQ E)).neg.iff fun _ ↦ by simp
  refine x.len.vector fun F r k ↦ ?_
  have d := entryCode (w.pull r) k
  refine ((pos.pull r).iteQ d d.negQ).congr fun i ↦ ?_
  dsimp [axis, j]
  split <;> simp

variable {v : ∀ i, Active (A i)}

theorem turnCode (a : ∀ i, (overQ (A i)).rank = n i)
    (M : SP E (fun i ↦ .integerMatrix (A i)))
    (x : SP E (fun i ↦ .integerVector (v i).val)) :
    SP E (fun i ↦ .integerVector (turn (a i) (v i)).val) := by
  have q := axisCode a (fun i ↦ (v i).property) M x
  have t : SP E (fun i ↦ .bit (decide (good (a i) (v i)))) := by
    have u := M.matrixVecZ x
    have w := M.matrixVecZ q
    refine (M.len.all (R := fun i j ↦
      0 ≤ (A i *ᵥ axis (a i) (v i).val (v i).property) j * (A i *ᵥ (v i).val) j) ?_).iff
      (fun _ ↦ Iff.rfl)
    intro F l j
    exact ((Run.zeroQ F).leQ ((entryCode (w.pull l) j).mulQ (entryCode (u.pull l) j))).iff
      fun _ ↦ by norm_cast
  refine (t.ite x (shiftCode M x q)).congr fun i ↦ ?_
  by_cases e : good (a i) (v i) <;> simp [turn,e]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Peel
