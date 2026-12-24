import TrimodularIP.Representatives.Box
import GroupOptimization.Circuits.Decomposition
import Mathlib.Tactic.Positivity

/-!
# Reducing a representing row to independent positions

The sign-preserving part of Lemma 2.1(a) is used in Proposition 4.1.
The subspace need not have a selected basis. Once the support is
independent, a fundamental circuit isolating a supported position recovers
its coefficient. We use Paper II's conformal decomposition and orthant step.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} {x a r : ι → ℝ}

/-- Independence of the coordinate functionals on a subspace. -/
def IndependentPositions (V : Submodule ℝ (ι → ℝ)) (S : Set ι) : Prop :=
  ∀ w : ι → ℝ, support w ⊆ S → (∀ v ∈ V, w ⬝ᵥ v = 0) → w = 0

private def weight (r x : ι → ℝ) : ι → ℝ :=
  fun i ↦ if 0 ≤ r i then x i else -x i

/-- The absolute-value objective is linear on a prescribed orthant. -/
private theorem cost_on_face (x : ι → ℝ) (h : Conforms a r) :
    cost a x = a ⬝ᵥ weight r x := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [weight]
  rcases lt_trichotomy (r i) 0 with hi | hi | hi
  · have hneg := nonpos_of_mul_nonneg_left (h i).2 hi
    rw [ite_eq_right hi.not_ge, abs_of_nonpos hneg, mul_neg, neg_mul]
  · simp [(h i).1 hi]
  · rw [ite_eq_left hi.le, abs_of_nonneg (nonneg_of_mul_nonneg_left (h i).2 hi)]

private theorem cost_direction {w : ι → ℝ} (hx : 0 ≤ x)
    (hs : support w ⊆ support r) (hp : ¬∃ i, 0 < r i * w i) :
    w ⬝ᵥ weight r x ≤ 0 := by
  push Not at hp
  refine sum_nonpos fun i _ ↦ ?_
  simp only [weight]
  rcases lt_trichotomy (r i) 0 with hi | hi | hi
  · rw [ite_eq_right hi.not_ge]
    exact mul_nonpos_of_nonneg_of_nonpos (nonneg_of_mul_nonpos_right (hp i) hi)
      (neg_nonpos.mpr (hx i))
  · have hwi : w i = 0 := by
      by_contra ne
      exact hs ne hi
    simp [hwi]
  · rw [ite_eq_left hi.le]
    exact mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right (hp i) hi) (hx i)

/-- A nonzero relation can be oriented so that moving to the first zero
coordinate is possible and does not increase the cost. -/
private theorem orient {w : ι → ℝ} (hx : 0 ≤ x) (hs : support w ⊆ support r)
    (hn : w ≠ 0) :
    ∃ d, (d = w ∨ d = -w) ∧ (∃ i, 0 < r i * d i) ∧ 0 ≤ d ⬝ᵥ weight r x := by
  have hp : (∃ i, 0 < r i * w i) ∨ (∃ i, 0 < r i * (-w) i) := by
    obtain ⟨i, hi⟩ := exists_coord hn
    have hri : r i ≠ 0 := hs hi
    rcases (mul_ne_zero hri hi).lt_or_gt with hl | hl
    · exact .inr ⟨i, by simpa using neg_pos.mpr hl⟩
    · exact .inl ⟨i, hl⟩
  by_cases p : ∃ i, 0 < r i * w i
  · by_cases he : 0 ≤ w ⬝ᵥ weight r x
    · exact ⟨w, .inl rfl, p, he⟩
    have hh : ∃ i, 0 < r i * (-w) i := by
      by_contra h
      apply he
      simpa using cost_direction hx (by simpa using hs : support (-w) ⊆ support r) h
    exact ⟨-w, .inr rfl, hh, by simpa using (le_of_not_ge he)⟩
  · exact ⟨-w, .inr rfl, hp.resolve_left p, by simpa using cost_direction hx hs p⟩

/-- Eliminate a coordinate dependence while staying on the chosen face.
The inequality permits weights that vanish on an arbitrary set. -/
theorem reduceSupport (V : Submodule ℝ (ι → ℝ)) (a x : ι → ℝ) (hx : 0 ≤ x) :
    ∃ r : ι → ℝ, Conforms r a ∧ (∀ v ∈ V, r ⬝ᵥ v = a ⬝ᵥ v) ∧
      cost r x ≤ cost a x ∧ IndependentPositions V (support r) := by
  classical
  let P (n : ℕ) := ∃ r : ι → ℝ, Conforms r a ∧ (∀ v ∈ V, r ⬝ᵥ v = a ⬝ᵥ v) ∧
    cost r x ≤ cost a x ∧ (support r).ncard = n
  have ex : ∃ n, P n := ⟨_, a, Conforms.refl a, fun _ _ ↦ rfl, le_rfl, rfl⟩
  obtain ⟨r, hr, hv, hb, hn⟩ := Nat.find_spec ex
  refine ⟨r, hr, hv, hb, fun w hs he ↦ ?_⟩
  by_contra hne
  obtain ⟨d, hd, hp, hcost⟩ := orient hx hs hne
  have ds : support d ⊆ support r := by
    rcases hd with rfl | rfl <;> simpa using hs
  have dz (v : ι → ℝ) (h : v ∈ V) : d ⬝ᵥ v = 0 := by
    rcases hd with rfl | rfl <;> simp [he v h]
  obtain ⟨t, i, ht, hi, hit, hc⟩ := boundary ds hp
  have hlt : support (r - t • d) ⊂ support r := by
    refine ⟨hc.subset, fun h ↦ ?_⟩
    have ho : i ∈ support (r - t • d) := h (ds hi)
    exact ho (sub_eq_zero.mpr hit)
  have bound : cost (r - t • d) x ≤ cost r x := by
    rw [cost_on_face x hc, cost_on_face x (Conforms.refl r), sub_dotProduct,
      smul_dotProduct, smul_eq_mul]
    exact sub_le_self _ (mul_nonneg ht.le hcost)
  have eq (v : ι → ℝ) (h : v ∈ V) : (r - t • d) ⬝ᵥ v = a ⬝ᵥ v := by
    rw [sub_dotProduct, smul_dotProduct, dz _ h, smul_zero, sub_zero, hv v h]
  have lo := Nat.find_min' ex (show P (support (r - t • d)).ncard from
    ⟨_, hc.trans hr, eq, bound.trans hb, rfl⟩)
  exact (Set.ncard_lt_ncard hlt).not_ge (hn ▸ lo)

/-- In an independent support, one can prescribe a single position while
zeroing all the others. A dual solution would otherwise be a dependence. -/
theorem IndependentPositions.isolate {S : Set ι} (hS : IndependentPositions V S)
    {i : ι} (hi : i ∈ S) :
    ∃ z ∈ V, z i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → z j = 0 := by
  classical
  let w : ι → ℝ := Pi.single i 1
  let b : ι → ℝ := fun j ↦ if j ∈ S ∧ j ≠ i then 0 else 1
  have hpos : 0 ≤ b := by
    intro j
    simp only [b, Pi.zero_apply]
    split <;> norm_num
  obtain ⟨z, a, hz, hl, hu, he, hc, _⟩ := boxDuality V w b hpos
  have aux (j : ι) (hj : j ∉ S ∨ j = i) (h : z i = 0) : a j = 0 := by
    have hz' : cost a b = 0 := by simpa [w, h] using hc
    have hh : |a j| * b j = 0 := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun k _ ↦ mul_nonneg (abs_nonneg (a k)) (hpos k))).mp hz' j (mem_univ _)
    rcases hj with hj | rfl <;> simpa [b, *] using hh
  refine ⟨z, hz, ?_, fun j hj hji ↦ ?_⟩
  · intro h
    have heq : a - w = 0 := by
      apply hS
      · intro j hj
        by_contra hm
        have hji : j ≠ i := fun e ↦ hm (e.symm ▸ hi)
        exact hj (by simp [w, hji, aux j (.inl hm) h])
      · intro v hv
        rw [sub_dotProduct, he _ hv, sub_self]
    have ha : a i = 1 := by simp [sub_eq_zero.mp heq, w]
    exact one_ne_zero (ha.symm.trans (aux i (.inr rfl) h))
  · have hb : b j = 0 := by simp [b, hj, hji]
    exact le_antisymm ((hu j).trans_eq hb) (by simpa [hb] using hl j)

/-- A specified nonzero coordinate is seen by a conforming circuit. -/
theorem conformalAt (hV : Stable V) (hx : x ∈ V) {i : ι} (hi : x i ≠ 0) :
    ∃ q, Circuit V q ∧ Conforms (realVec q) x ∧ q i ≠ 0 := by
  obtain ⟨l, hl⟩ := decomposition hV hx
  have exists_term (m : List (Term ι)) (hm : total m i ≠ 0) :
      ∃ t ∈ m, t.dir i ≠ 0 := by
    induction m with
    | nil => simp at hm
    | cons t m ih =>
      by_cases ht : t.dir i ≠ 0
      · exact ⟨t, List.mem_cons_self, ht⟩
      obtain ⟨u, hu, hn⟩ := ih (by simpa [Term.value, not_ne_iff.mp ht] using hm)
      exact ⟨u, List.mem_cons_of_mem _ hu, hn⟩
  obtain ⟨t, ht, hn⟩ := exists_term l (by rwa [hl.sum])
  exact ⟨t.dir, (hl.terms _ ht).2.1, (hl.terms _ ht).2.2, hn⟩

/-- Isolating circuits are the inverse columns in Lemma 2.1(a). -/
theorem IndependentPositions.circuit {S : Set ι} (hS : IndependentPositions V S)
    (hV : Stable V) {i : ι} (hi : i ∈ S) :
    ∃ q, Circuit V q ∧ q i ≠ 0 ∧ ∀ j ∈ S, j ≠ i → q j = 0 := by
  obtain ⟨z, hz, hn, hs⟩ := hS.isolate hi
  obtain ⟨q, hq, hc, hi'⟩ := conformalAt hV hz hn
  refine ⟨q, hq, hi', fun j hj hji ↦ ?_⟩
  simpa using (hc j).1 (hs j hj hji)

end GroupOptimization.TrimodularIP.Representatives
