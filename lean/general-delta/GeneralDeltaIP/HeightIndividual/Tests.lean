import GeneralDeltaChallenges.HeightErase

/-! # Realizing each trimmed comparison separately

If all nonzero active coefficients are negative, the interior margin
forces the original reading to be at most minus the margin. The
trimmed reading then cannot be positive. Negating the coefficients
gives the other sign. A single surviving coordinate suffices.
-/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Matrix Finset Gain
open scoped Classical

variable {n : ℕ} {F : Finset (Fin n)} {δ : ℝ} {x : Fin n → ℝ}

private theorem hasOne {z : Fin n → ℤ} (small : ∀ i, |z i| ≤ 1)
    (pos : 0 < δ) (box : Interior F δ x) {i : Fin n} (hi : i ∈ F) (nz : z i ≠ 0)
    (high : -δ < realGain z ⬝ᵥ x) : ∃ j ∈ F, z j = 1 := by
  by_contra! none
  have down (j) (hj : j ∈ F) : z j ≤ 0 := by
    have := (abs_le.mp (small j)).2
    have := none j hj
    omega
  have neg (j) : 0 ≤ -(realGain z j * x j) := by
    by_cases hj : j ∈ F
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (Int.cast_nonpos.mpr (down j hj)) (pos.le.trans (box.2 j hj).1))
    simp [box.1 j hj]
  have leading : z i = -1 := by
    have := (abs_le.mp (small i)).1
    have := down i hi
    omega
  have h := single_le_sum (f := fun j ↦ -(realGain z j * x j)) (fun j _ ↦ neg j) (mem_univ i)
  rw [sum_neg_distrib,show realGain z i = -1 by simp [realGain,leading],neg_one_mul,neg_neg] at h
  unfold dotProduct at high
  linarith [(box.2 i hi).1]

theorem individual : Individual := by
  intro n H D B F δ x p q ok clean pos box real trim j
  let S := F \ D.zone B (2*H)
  let u := fun i ↦ if i ∈ S then room H else 0
  have nonneg (i) : 0 ≤ u i := by
    unfold u room
    split <;> positivity
  by_cases zero : D.value j q = 0
  · exact ⟨0,fun i ↦ ⟨le_rfl,nonneg i⟩,by simp [Atlas.reads,zero]⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (show D.live F j ≠ ∅ from fun h ↦
    zero (sub_eq_zero.mpr (congrArg q (clean j h))))
  obtain ⟨hi,nz⟩ := mem_filter.mp hi
  have pick : ∃ a ∈ F, (D.z j a = 1 ∧ 0 < D.value j q) ∨ (D.z j a = -1 ∧ D.value j q < 0) := by
    rcases lt_or_gt_of_ne zero with neg | high
    · have low : -δ < realGain (-D.z j) ⬝ᵥ x := by
        rw [show realGain (-D.z j) = -realGain (D.z j) by ext; simp [realGain],
          neg_dotProduct,neg_lt_neg_iff]
        exact (real.2 j).trans_lt (lt_of_not_ge fun ge ↦ neg.not_ge (trim.lower j ge))
      obtain ⟨a,ha,eq⟩ := hasOne (z := -D.z j) (fun i ↦ by simpa using ok.unit j i)
        pos box hi (by simpa using nz) low
      exact ⟨a,ha,.inr ⟨by rw [Pi.neg_apply] at eq; omega,neg⟩⟩
    have low : -δ < realGain (D.z j) ⬝ᵥ x :=
      (lt_of_not_ge fun le ↦ high.not_ge (trim.upper j le)).trans_eq (real.2 j).symm
    obtain ⟨a,ha,eq⟩ := hasOne (ok.unit j) pos box hi nz low
    exact ⟨a,ha,.inl ⟨eq,high⟩⟩
  obtain ⟨a,ha,sign⟩ := pick
  have keep : a ∈ S := by
    refine mem_sdiff.mpr ⟨ha,fun h ↦ zero (trim.vanishes j ?_)⟩
    have nz' : D.z j a ≠ 0 := by rcases sign with h|h <;> omega
    rw [← ok.support j a nz']
    exact (mem_filter.mp h).2
  have size : |D.value j q| ≤ room H := by
    refine (abs_sub _ _).trans ?_
    unfold room
    linarith [trim.range (D.left j),trim.range (D.right j)]
  refine ⟨Pi.single a |D.value j q|,?_,?_⟩
  · intro b
    change _ ∧ _ ≤ u b
    by_cases eq : b = a
    · subst b
      simpa [u,keep] using And.intro (abs_nonneg (D.value j q)) size
    simpa [Pi.single_eq_of_ne eq] using nonneg b
  rw [Atlas.reads,dotProduct_single]
  rcases sign with ⟨eq,h⟩ | ⟨eq,h⟩
  · simp [realGain,eq,abs_of_pos h]
  simp [realGain,eq,abs_of_neg h]

end GroupOptimization.GeneralDeltaIP.Terrain
