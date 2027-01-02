import TrimodularIP.BitCode.ShortQuery

/-!
# Threshold width is separate from the close-row promise

In Lemma 3.3(a) the same one-dimensional LP query meets every threshold
in this family. Only the threshold changes. This concerns the input
promise, and implies no running-time lower bound.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Issues.Threshold

open Matrix Circuits GroupSFM.Machine RationalTape Margin Nearby UnitBox

def X : UnitBox (Fin 1) 1 where
  Q := Matrix.of fun _ _ ↦ 2
  a := 0
  fixed := ∅

theorem admissible : X.Admissible := by
  constructor
  · apply linearIndependent_unique_iff.mpr
    intro h
    have he := congrFun h 0
    change ((2 : ℤ) : ℝ) = 0 at he
    norm_num at he
  intro f
  norm_num [Matrix.det_fin_one,X]

theorem slack_zero (i : Fin 1) : X.slack (liftQ 0) i = 0 := by
  simp [slack,X,liftQ,mulVec,dotProduct]

theorem closeRows (K : ℕ) : X.CloseRows (liftQ 0) K {0} 2 1 := by
  refine ⟨.inl rfl,?_,⟨?_,⟨0,by norm_num⟩,?_⟩,?_⟩
  · rw [Finset.coe_singleton,linearIndepOn_singleton_iff]
    intro h
    have he := congrFun h 0
    change ((2 : ℤ) : ℝ) = 0 at he
    norm_num at he
  · intro i hi
    exact (hi (by simp [Subsingleton.elim i 0])).elim
  · intro x
    simp [dotProduct,mulVec,X]
  simp [slack_zero]

/-- For fixed K, all fields except the threshold are constant in b. -/
def sample (K b : ℕ) : Reference K where
  m := 1
  n := 1
  X := X
  w := 0
  t := -((2 ^ b : ℕ) : ℤ)
  u := 0
  J := {0}
  valid := admissible
  near := ⟨2,1,closeRows K⟩

theorem query (K b : ℕ) :
    (sample K b).X.LPQuery (sample K b).w (sample K b).t (liftQ (sample K b).u) := by
  constructor
  · change X.Feasible (liftQ 0)
    exact ⟨fun i ↦ by simp [slack_zero],fun i _ ↦ slack_zero i⟩
  simp [sample,dotProduct]

theorem wide (K b : ℕ) : b < (Value.rat (sample K b).t).width := by
  have h : b < (2 ^ b : ℕ).size := Nat.lt_size.mpr le_rfl
  simp only [Value.width,ratSize,Rat.num_intCast,sample,Int.natAbs_neg,Int.natAbs_natCast]
  omega

/-- Any prescribed degree and threshold-width bound fail simultaneously,
even with fixed dimensions, fixed query and any fixed neighborhood budget. -/
theorem counterexample (K d B : ℕ) :
    ∃ b, let r := sample K b;
      r.X.LPQuery r.w r.t (liftQ r.u) ∧ r.parameter = (sample K 0).parameter ∧
      B < (Value.rat r.t).width ∧ ¬ r.ShortData d := by
  let b := max B (4 ^ d)
  have h := wide K b
  refine ⟨b,query K b,rfl,lt_of_le_of_lt (le_max_left ..) h,?_⟩
  intro hs
  have he : (Value.rat (sample K b).t).width ≤ 4 ^ d := (le_max_right ..).trans hs
  exact h.not_ge (he.trans (le_max_right ..))

end GroupOptimization.TrimodularIP.Issues.Threshold
