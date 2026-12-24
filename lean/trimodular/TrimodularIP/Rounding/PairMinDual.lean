import TrimodularIP.Rounding.PairMinimum
import TrimodularIP.Sites.Orthogonal

/-! # A signed site certificate for the minimum in Appendix A.4 -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Neighbors

open Circuits Sites Representatives Matrix Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {i : ι} {S : Finset ι} {w : ι → ℤ}

/-- Maximize minus the designated coordinate. The two bounds at a site
fix its value. Elsewhere only the nonnegativity bound is active. -/
theorem site_dual_row (hw : ConePoint V w) (S : Finset ι) (i : ι) :
    ∃ y ∈ V, 0 ≤ y ∧ (∀ s ∈ S, y s = (w s : ℝ)) ∧
      ∃ a : ι → ℝ, (∀ z ∈ V, a ⬝ᵥ z = z i) ∧
        ∀ j ∉ S, 0 ≤ a j ∧ a j * y j = 0 := by
  let A : V →ₗ[ℝ] (ι ⊕ ι → ℝ) := LinearMap.pi fun j ↦ j.elim
    (fun t ↦ if t ∈ S then (LinearMap.proj t).comp V.subtype else 0)
    (fun t ↦ -((LinearMap.proj t).comp V.subtype))
  let b : ι → ℝ := fun t ↦ if t ∈ S then (w t : ℝ) else 0
  let B := Sum.elim b (-b)
  have ok (y : V) : A y ≤ B ↔ 0 ≤ y.val ∧ ∀ s ∈ S, y.val s = (w s : ℝ) := by
    constructor
    · intro h
      have hl (j : ι) : b j ≤ y.val j := neg_le_neg_iff.mp (h (.inr j))
      refine ⟨fun j ↦ le_trans ?_ (hl j), fun j hj ↦ le_antisymm ?_ ?_⟩
      · have : 0 ≤ w j := hw.2 j
        by_cases hj : j ∈ S <;> simp [b, hj, this]
      · simpa [A, B, b, hj] using h (.inl j)
      · simpa [b, hj] using hl j
    · rintro ⟨hp, hs⟩ (j|j)
      · by_cases hj : j ∈ S
        · simp [A, B, b, hj, hs j hj]
        · simp [A, B, b, hj]
      · change -y.val j ≤ -b j
        apply neg_le_neg
        by_cases hj : j ∈ S
        · simp [b, hj, hs j hj]
        · simpa [b, hj] using hp j
  obtain ⟨y, p, hy, hp, hd, _, hc⟩ := finiteLPDuality A B
    (-((LinearMap.proj i).comp V.subtype))
    ⟨⟨realVec w, hw.1⟩, (ok _).mpr ⟨fun j ↦ by simpa using hw.2 j, fun _ _ ↦ rfl⟩⟩
    ⟨0, fun z hz ↦ neg_nonpos.mpr (((ok z).mp hz).1 i)⟩
  let a : ι → ℝ := fun j ↦ p (.inr j) - (if j ∈ S then p (.inl j) else 0)
  refine ⟨y.val, y.property, ((ok y).mp hy).1, ((ok y).mp hy).2, a, ?_, ?_⟩
  · intro z hz
    have h := hd ⟨z, hz⟩
    rw [dotProduct, Fintype.sum_sum_type, ← sum_add_distrib] at h
    change _ = -z i at h
    rw [← neg_inj, ← h, dotProduct, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S <;> simp [A, a, hj]
    ring
  · intro j hj
    have h : p (.inr j) * (-b j - -y.val j) = 0 := hc (.inr j)
    exact ⟨by simpa [a, hj] using hp (.inr j), by simpa [a, hj, b] using h⟩

/-- With a positive attained minimum off the sites, select a unit circuit
in the orthogonal space through the objective coordinate. Conformity
preserves complementary slackness on all the remaining coordinates. -/
theorem site_dual_circuit (hv : UnitSpace V) {a y : ι → ℝ} (hi : i ∉ S)
    (hp : 0 < y i) (ha : ∀ z ∈ V, a ⬝ᵥ z = z i)
    (hc : ∀ j ∉ S, 0 ≤ a j ∧ a j * y j = 0) :
    ∃ q, Circuit (orth V) q ∧ q i = 1 ∧
      ∀ j ∉ S, j ≠ i → q j ≤ 0 ∧ realVec q j * y j = 0 := by
  let d : ι → ℝ := Pi.single i 1 - a
  have hd : d ∈ orth V := by
    intro z hz
    dsimp [d]
    rw [sub_dotProduct, single_dotProduct, one_mul, ha _ hz, sub_self]
  have he : d i = 1 := by
    have h := (mul_eq_zero.mp (hc i hi).2).resolve_right hp.ne'
    simp [d, h]
  obtain ⟨q, hq, hcon, hn⟩ := conformalAt hv.dual.stable hd (i := i) (by simp [he])
  refine ⟨q, hq, ?_, fun j hj hji ↦ ?_⟩
  · have h := (hcon i).2
    rw [he, mul_one] at h
    have h0 : 0 ≤ q i := by simpa using h
    have := abs_le.mp (hv.dual.unit q hq i)
    omega
  · have hjd : d j = -a j := by simp [d, hji]
    rcases (hc j hj).1.eq_or_lt with h | h
    · have hz := (hcon j).1 (by rw [hjd, ← h, neg_zero])
      have hq0 : q j = 0 := by simpa using hz
      simp [hq0]
    · have hdj : d j < 0 := by rw [hjd]; exact neg_neg_of_pos h
      have hyj := (mul_eq_zero.mp (hc j hj).2).resolve_left h.ne'
      exact ⟨by simpa using nonpos_of_mul_nonneg_left (hcon j).2 hdj, by rw [hyj, mul_zero]⟩

/-- Every integral optimizer of the real fiber problem admits a tight
lower bound with site coefficients in {-1,0,1}. -/
theorem site_lower_bound (hv : UnitSpace V) (hw : ConePoint V w)
    (hm : ∀ z ∈ V, 0 ≤ z → (∀ s ∈ S, z s = (w s : ℝ)) → (w i : ℝ) ≤ z i) :
    ∃ c : ι → ℤ, (∀ j, |c j| ≤ 1) ∧ (∀ j ∉ S, c j = 0) ∧
      (∀ z ∈ V, 0 ≤ z → realVec c ⬝ᵥ z ≤ z i) ∧
      realVec c ⬝ᵥ realVec w = (w i : ℝ) := by
  by_cases hi : i ∈ S
  · refine ⟨Pi.single i 1, fun j ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩
    · by_cases h : j = i <;> simp [h]
    · have h : j ≠ i := fun e ↦ hj (e.symm ▸ hi)
      simp [h]
    · intro z _ _
      rw [show realVec (Pi.single i 1) = Pi.single i 1 by ext; simp [Pi.single_apply],
        single_dotProduct, one_mul]
    · rw [show realVec (Pi.single i 1) = Pi.single i 1 by ext; simp [Pi.single_apply],
        single_dotProduct, one_mul]
      rfl
  by_cases h0 : w i = 0
  · refine ⟨0, by simp, by simp, fun z _ hz ↦ ?_, ?_⟩
    · simpa [realVec] using hz i
    · simp [h0]
  obtain ⟨y, hy, hn, he, a, ha, hc⟩ := site_dual_row hw S i
  have hmin := hm _ hy hn he
  have hwpos : 0 < w i := lt_of_le_of_ne (hw.2 i) (Ne.symm h0)
  have hp : 0 < y i := lt_of_lt_of_le (by exact_mod_cast hwpos) hmin
  obtain ⟨q, hq, hqi, hqc⟩ := site_dual_circuit hv hi hp ha hc
  let c : ι → ℤ := fun j ↦ if j ∈ S then -q j else 0
  let r : ι → ℝ := Pi.single i 1 - realVec q
  have hr (z : ι → ℝ) (hz : z ∈ V) : r ⬝ᵥ z = z i := by
    dsimp [r]
    rw [sub_dotProduct, single_dotProduct, one_mul, hq.elementary.mem z hz, sub_zero]
  have eq (j : ι) (hj : j ∈ S) : realVec c j = r j := by
    have hji : j ≠ i := fun e ↦ hi (e ▸ hj)
    simp [r, c, hj, hji]
  have off (j : ι) (hj : j ∉ S) : 0 ≤ r j ∧ r j * y j = 0 := by
    by_cases hji : j = i
    · subst j
      simp [r, hqi]
    · obtain ⟨h1, h2⟩ := hqc j hj hji
      constructor
      · simp [r, hji, h1]
      · simpa [r, hji] using h2
  have lower (z : ι → ℝ) (hz : z ∈ V) (hz' : 0 ≤ z) : realVec c ⬝ᵥ z ≤ z i := by
    rw [← hr z hz]
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hz' j)
    by_cases hj : j ∈ S
    · exact (eq j hj).le
    · simpa [c, hj] using (off j hj).1
  refine ⟨c, fun j ↦ ?_, fun j hj ↦ by simp [c, hj], lower, ?_⟩
  · by_cases hj : j ∈ S
    · simpa [c, hj] using hv.dual.unit _ hq j
    · simp [c, hj]
  · refine le_antisymm (lower _ hw.1 (fun j ↦ by simpa using hw.2 j)) (hmin.trans_eq ?_)
    rw [← hr y hy]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · rw [eq j hj, he j hj, realVec_apply]
    · simp [(off j hj).2, c, hj]

/-- The dual argument of Appendix A.4. Adding one site can lower the
minimum by at most one, even against a real competitor. -/
theorem site_minimum_drop (hv : UnitSpace V) (hw : ConePoint V w)
    (hm : ∀ z ∈ V, 0 ≤ z → (∀ s ∈ S, z s = (w s : ℝ)) → (w i : ℝ) ≤ z i)
    {k : ι} {v : ι → ℝ} (hp : v ∈ V) (hn : 0 ≤ v)
    (hs : ∀ s ∈ S, v s = (w s : ℝ) + (if s = k then 1 else 0)) :
    (w i : ℝ) - 1 ≤ v i := by
  obtain ⟨c, hc, hz, hl, he⟩ := site_lower_bound hv hw hm
  have hd : realVec c ⬝ᵥ v = realVec c ⬝ᵥ (realVec w + Pi.single k 1) := by
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [hs j hj, Pi.single_apply]
    · simp [hz j hj]
  refine le_trans ?_ (hl _ hp hn)
  rw [hd, dotProduct_add, he, dotProduct_single, mul_one, realVec_apply]
  have hk : (-1 : ℝ) ≤ c k := by exact_mod_cast (abs_le.mp (hc k)).1
  linarith

section
variable {i k : ι} {S : Finset ι} {x v : ι → ℤ}

/-- Choose an integral optimizer by well-ordering. TU rounding proves
optimality over the real fiber. Apply the signed dual bound to the
competitor with one extra site. -/
theorem pair_minimum_dual
    (hv : UnitSpace V) (hk : k ∈ S) (hx : ConePoint V x)
    (hp : ConePoint V v) (hi : v i = 0)
    (hs : ∀ s ∈ S, v s = x s + (if s = k then 1 else 0)) :
    ∃ w, ConePoint V w ∧ (∀ s ∈ S, w s = x s) ∧ w i ≤ 1 ∧
      ∀ y ∈ V, 0 ≤ y → (∀ s ∈ S, y s = (x s : ℝ)) → (w i : ℝ) ≤ y i := by
  let P (n : ℕ) := ∃ z, ConePoint V z ∧ (∀ s ∈ S, z s = x s) ∧ (z i).toNat = n
  have ex : ∃ n, P n := ⟨_, x, hx, fun _ _ ↦ rfl, rfl⟩
  obtain ⟨w, hw, he, hwmin⟩ := Nat.find_spec ex
  have hm (y : ι → ℝ) (hy : y ∈ V) (hn : 0 ≤ y)
      (hys : ∀ s ∈ S, y s = (x s : ℝ)) : (w i : ℝ) ≤ y i := by
    obtain ⟨z, hz, hr, hf⟩ := hv.round hy (-(LinearMap.proj i))
    have hc : ConePoint V z := ⟨hz, fun j ↦ (Int.floor_nonneg.mpr (hn j)).trans (hr j).1⟩
    have hzs (s : ι) (h : s ∈ S) : z s = x s :=
      le_antisymm (by simpa [hys s h] using (hr s).2) (by simpa [hys s h] using (hr s).1)
    have hmin := Nat.find_min' ex (show P (z i).toNat from ⟨z, hc, hzs, rfl⟩)
    have hz0 : 0 ≤ z i := hc.2 i
    have hle : w i ≤ z i := by omega
    exact (Int.cast_le.mpr hle).trans (by simpa using hf)
  refine ⟨w, hw, he, ?_, hm⟩
  have hbound := site_minimum_drop hv hw (S := S) (i := i) (k := k)
    (fun z hz hn hz' ↦ hm z hz hn (fun s h ↦ by rw [hz' s h, he s h]))
    hp.1 (fun j ↦ by simpa using hp.2 j)
    (fun s h ↦ by by_cases e : s = k <;> simp [hs s h, he s h, e, hs k hk, he k hk])
  simp [hi] at hbound
  exact_mod_cast hbound

end
end GroupOptimization.TrimodularIP.Neighbors


