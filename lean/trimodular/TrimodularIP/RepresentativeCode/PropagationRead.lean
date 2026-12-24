import TrimodularIP.RepresentativeCode.Propagation

/-! # Reading the greatest reached source and bounding the propagation table -/
set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
open Matrix Finset Circuits Representatives Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ} {M : ∀ u, Mat ℤ (m u) (n u)}

theorem readCode (hn : SP E (fun u ↦ .idx (n u)))
    (hB : SP E (fun u ↦ .integerMatrix (table (M u) (n u)))) :
    SP E (fun u ↦ .integerVector (solution (M u))) := by
  have hb : SP E (fun u ↦ .mat (overQ (table (M u) (n u)))) := hB
  refine hn.vector fun D l hi ↦ ?_
  have row := (hb.pull l).line hi
  have idx := row.len.selectIndex
    (R := fun i j ↦ table (M i.1) (n i.1) i.2 j ≠ 0)
    (fun i ↦ found (M i.1) i.2) fun U r hj ↦
      (((row.pull r).entry hj).eqQ (Run.zeroQ U)).neg.iff fun _ ↦ by simp [overQ]
  exact row.entry idx

theorem stored (hn : SP E (fun u ↦ .idx (n u))) :
    Storage E n (fun u k ↦ .integerMatrix (table (M u) k)) (fun _ _ _ ↦ True) := by
  have t := hn.idx_time
  constructor
  · refine ((((t.mul ((t.add t).add (.const 1))).add t).add (.const 1)).pull Sigma.fst).mono
      fun i ↦ ?_
    exact (Value.mat_words (overQ (table (M i.1) i.2.val))).le
  refine (Small.const 3).mono fun i ↦ Finset.sup_le fun j _ ↦ Finset.sup_le fun k _ ↦ ?_
  change RationalTape.ratSize (table (M i.1) i.2.val j k : ℚ) ≤ 3
  obtain ⟨hl,hu⟩ := abs_le.mp (bounded (M i.1) i.2.val j k)
  generalize table (M i.1) i.2.val j k = z at hl hu ⊢
  interval_cases z <;> decide

end GroupOptimization.TrimodularIP.RepresentativeCode.Propagation
