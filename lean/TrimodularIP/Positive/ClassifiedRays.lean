import TrimodularIP.Positive.Classification

/-! # Ray bounds for each of the three alternatives in Lemma 10.3, Step 3 -/

namespace GroupOptimization.TrimodularIP.Positive

open Circuits Matrix Sites Representatives Marked Negative Finset Function

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n : ℕ}
  {D : Matrix ι (Fin n) ℤ} {F : Matrix κ (Fin n) ℝ} {γ q : Fin n → ℤ}
  {j : κ} {v : Fin n → ℝ} {S : Set ι} {b : ι ⊕ κ → ℤ}

omit [Fintype ι] in
/-- Each centered reading is at most a third on the target residue. -/
theorem Triple.target_bound {m : κ → ℤ} (t : Triple D F j S m)
    (hx : InQ3 D F (realVec q)) : phi F m (realVec q) ≤ 1 := by
  rw [phi,dotProduct,← sum_neg_distrib]
  calc
    _ ≤ ∑ i, (m i : ℝ) * (1/3) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [realVec_apply,← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [(hx.2 i).1])
        (Int.cast_nonneg (show 0 ≤ m i from t.nonneg i))
    _ = 1 := by rw [← sum_mul,← Int.cast_sum,t.count]; norm_num

/-- A height-three ray excludes both a position and a difference. -/
theorem Certificate.triple_by_cases (h : Certificate D F j v S b) (hm : MassRows D F γ)
    (hq : PositionRay D q) (ho : On D S (realVec q)) (hg : gain F j (realVec q) = 3) :
    ∃ m, Triple D F j S m := by
  rcases h.classify with ⟨i,hi⟩ | ⟨k,l,hd⟩ | ht
  · have he := hi _ ho hq.nonneg
    rw [hg,← realVec_mulVec] at he
    rcases hq.binary hm.tu i with e|e <;> norm_num [e] at he
  · have he := hd _ ho hq.nonneg
    linarith [(abs_le.mp (hm.loose_le hq l)).2,(abs_le.mp (hm.loose_le hq k)).1]
  exact ht

/-- At height two the common residue puts all loose readings between
−1/3 and 2/3. Each alternative therefore bounds the height by one. -/
theorem Certificate.no_two_by_cases (h : Certificate D F j v S b) (hm : MassRows D F γ)
    (hq : PositionRay D q) (ho : On D S (realVec q)) : gain F j (realVec q) ≠ 2 := by
  intro hg
  obtain ⟨t,ht⟩ := hm.gain_eq q j
  rw [hg] at ht
  have eq : 2 = γ ⬝ᵥ q + 3 * t := by exact_mod_cast ht
  have hr : TargetResidue γ q := by unfold TargetResidue; omega
  have hx := hm.target_in_box hq hr
  rcases h.classify with ⟨i,hi⟩ | ⟨k,l,hd⟩ | ⟨m,hm'⟩
  · linarith [hi _ ho hq.nonneg,(hx.1 i).2]
  · linarith [hd _ ho hq.nonneg,(hx.2 l).2,(hx.2 k).1]
  linarith [hm'.dominates _ ho hq.nonneg,hm'.target_bound hx]

end GroupOptimization.TrimodularIP.Positive
