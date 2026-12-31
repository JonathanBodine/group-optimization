import GeneralDeltaIP.FlowCone.Vertices

/-! # Moving integral circulations up to the first tight inequality -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

variable {V I : Type} [Fintype I] {f : I → Dart V} {z c x : I → ℤ}
  {e : I} {S X : Finset V}

theorem first_boundary {J : Type} [Fintype J] (a b : J → ℤ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, a i = 0 → b i = 0) (pos : ∃ i, 0 < b i) :
    ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ (∀ i, t * b i ≤ r * a i) ∧
      ∃ j, 0 < a j ∧ t * b j = r * a j := by
  let U := univ.filter (fun i ↦ 0 < b i)
  have h : U.Nonempty := by
    obtain ⟨i,hi⟩ := pos
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,least⟩ := U.exists_min_image (fun i ↦ (a i : ℚ) / b i) h
  have pk := (mem_filter.mp hk).2
  have ak : 0 < a k := lt_of_le_of_ne (ha k) (fun e ↦ pk.ne' (hb k e.symm))
  refine ⟨b k,a k,pk,ak,?_,k,ak,mul_comm _ _⟩
  intro i
  by_cases p : 0 < b i
  · have bound := (div_le_div_iff₀ (show (0:ℚ) < b k by exact_mod_cast pk)
      (show (0:ℚ) < b i by exact_mod_cast p)).mp (least i (mem_filter.mpr ⟨mem_univ _,p⟩))
    rw [mul_comm (b k)]
    exact_mod_cast bound
  exact (mul_nonpos_of_nonneg_of_nonpos ak.le (not_lt.mp p)).trans (mul_nonneg pk.le (ha i))

variable [Fintype V]

def test (X : Finset V) (f : I → Dart V) (z : I → ℤ) (x : I → ℤ) :
    I ⊕ Finset V × I → ℤ
  | .inl i => x i
  | .inr (S,i) =>
    if wide X S ∧ crosses S (f i) ∧ 0 < z i then load f x S - 2 * x i else 0

theorem test_step (r t : ℤ) (j : I ⊕ Finset V × I) :
    test X f z (r • z - t • x) j = r * test X f z z j - t * test X f z x j := by
  rcases j with i|⟨S,i⟩
  · simp [test]
  by_cases h : wide X S ∧ crosses S (f i) ∧ 0 < z i
  · simp only [test,ite_eq_left h,load_sub,load_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  simp [test,h]

theorem test_ok (pos : ∀ i, 0 ≤ z i) (hz : confined X f z) (hw : within z x) (flow : flux f x = 0)
    (nn : ∀ j, 0 ≤ test X f z x j) : Feasible f x := by
  have h : ∀ i, 0 ≤ x i := fun i ↦ nn (.inl i)
  refine of_wide (hz.restrict hw) h flow ?_
  intro S i hs hc hp
  have p : 0 < z i := by
    have := pos i
    have ne : z i ≠ 0 := fun he ↦ hp.ne' (hw i he)
    omega
  have := nn (.inr (S,i))
  exact sub_nonneg.mp (by simpa [test,hs,hc,p] using this)

theorem push (hz : confined X f z) (ok : Feasible f z)
    (thin : ∀ S i, wide X S → crosses S (f i) → 0 < z i → 2 * z i < load f z S)
    (cheap : c ⬝ᵥ z < 0) (hw : within z x) (flow : flux f x = 0)
    (free : c ⬝ᵥ x = 0) (ex : ∃ i, 0 < x i) :
    ∃ y, within z y ∧ Feasible f y ∧ c ⬝ᵥ y < 0 ∧
      ((∃ i, 0 < z i ∧ y i = 0) ∨ ∃ S i, wide X S ∧ crosses S (f i) ∧
        0 < y i ∧ 2 * y i = load f y S) := by
  have nn : ∀ j, 0 ≤ test X f z z j := by
    rintro (i|⟨S,i⟩)
    · exact ok.nonneg _
    simp only [test]
    split
    · next h => exact sub_nonneg.mpr (ok.cut _ _ h.2.1)
    · exact le_rfl
  have same : ∀ j, test X f z z j = 0 → test X f z x j = 0 := by
    rintro (i|⟨S,i⟩)
    · exact hw _
    simp only [test]
    split
    · next h =>
        have := thin S i h.1 h.2.1 h.2.2
        omega
    · exact id
  obtain ⟨v,hv⟩ := ex
  obtain ⟨r,t,pr,pt,le,j,hj,eq⟩ := first_boundary _ _ nn same ⟨.inl v,hv⟩
  let y := r • z - t • x
  have sub := (within.smul (z := z) (x := z) (fun _ h ↦ h) r).sub (hw.smul t)
  have flow' : flux f y = 0 := by
    rw [show y = _ from rfl,flux_sub,flux_smul,flux_smul,ok.flow,flow,smul_zero,smul_zero,sub_zero]
  have pos : Feasible f y := test_ok (ok.nonneg) hz sub flow' (fun i ↦ by
    rw [test_step]
    exact sub_nonneg.mpr (le i))
  refine ⟨y,sub,pos,?_,?_⟩
  · unfold y
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,free,smul_zero,sub_zero,smul_eq_mul]
    exact mul_neg_of_pos_of_neg pr cheap
  have hit : test X f z y j = 0 := by rw [test_step,eq,sub_self]
  rcases j with i|⟨S,i⟩
  · exact .inl ⟨i,hj,hit⟩
  simp only [test] at hj hit
  by_cases h : wide X S ∧ crosses S (f i) ∧ 0 < z i
  · rw [ite_eq_left h] at hit
    ·
      rcases (pos.nonneg i).eq_or_lt with w|w
      · exact .inl ⟨i,h.2.2,w.symm⟩
      exact .inr ⟨S,i,h.1,h.2.1,w,(sub_eq_zero.mp hit).symm⟩
  · simp [h] at hj

end GroupOptimization.GeneralDeltaIP.Flow.Cone
