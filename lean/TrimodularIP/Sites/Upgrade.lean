import TrimodularIP.Sites.Clear

/-!
# Lemma 5.5, the coefficient upgrade

The same numerator as in the final rounding step exposes the entire
double-equality face. This permits clearing it without a separate
intermediate restriction. All numerical estimates on circuits are
integer inequalities.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Selection

variable {g h q : ι → ℤ} {J T U : Finset ι} {j : ℤ}

theorem scaled_round (hv : UnitSpace V) (d p : ℤ) (hd : 0 < d) (hp : 1 ≤ p)
    (b : ι → ℤ) (hi : ∀ q : ι → ℤ, realVec q ∈ V → d ∣ b ⬝ᵥ q)
    (hr : ∀ q, Circuit V q → 0 ≤ q → d * (∑ i ∈ T, q i) ≤ p * (b ⬝ᵥ q)) :
    ∃ P ⊆ T, (T.card : ℤ) ≤ p * P.card ∧ ∀ q, Circuit V q → 0 ≤ q →
      d * (∑ i ∈ P, q i) ≤ b ⬝ᵥ q := by
  let a := (d : ℝ)⁻¹ • realVec b
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hai : IntegralOn V a := by
    intro q hq
    obtain ⟨z,hz⟩ := hi q hq
    refine ⟨z,?_⟩
    rw [smul_dotProduct,smul_eq_mul,realVec_dot,hz,Int.cast_mul,inv_mul_cancel_left₀ hd'.ne']
  have hdom : Dom V (p • b) d T := by
    refine of_circuits hv fun q hq hn ↦ ?_
    rw [smul_dotProduct,smul_eq_mul]
    exact hr q hq hn
  have hs (x) (hx : x ∈ V) (hn : 0 ≤ x) : (p : ℝ)⁻¹ * ∑ i ∈ T, x i ≤ a ⬝ᵥ x := by
    have h := hdom x hx hn
    rw [real_zsmul,smul_dotProduct,smul_eq_mul] at h
    rw [smul_dotProduct,smul_eq_mul,inv_mul_le_iff₀ hp0,← mul_assoc,
      mul_comm (p:ℝ),mul_assoc,le_inv_mul_iff₀ hd']
    exact h
  obtain ⟨P,hP,hsize,hle⟩ := domination_rounding hv hv.dual hai T (inv_nonneg.mpr hp0.le)
    (inv_le_one_of_one_le₀ hp') hs
  refine ⟨P,hP,?_,fun q hq hn ↦ ?_⟩
  · rw [inv_mul_le_iff₀ hp0] at hsize
    exact_mod_cast hsize
  have h := hle _ hq.elementary.mem (fun i ↦ by simpa using hn i)
  rw [smul_dotProduct,smul_eq_mul,realVec_dot,le_inv_mul_iff₀ hd'] at h
  simp only [realVec_apply] at h
  exact_mod_cast h

def numerator (g h : ι → ℤ) (j : ℤ) (T : Finset ι) : ι → ℤ :=
  if j = 1 then (4:ℤ) • g - h - (3:ℤ) • countRow T
  else (5:ℤ) • g + h - (9:ℤ) • countRow T

theorem num_dot (g h : ι → ℤ) (j : ℤ) (T : Finset ι) (q : ι → ℤ) :
    numerator g h j T ⬝ᵥ q =
    if j = 1 then 4 * (g ⬝ᵥ q) - h ⬝ᵥ q - 3 * ∑ i ∈ T, q i
    else 5 * (g ⬝ᵥ q) + h ⬝ᵥ q - 9 * ∑ i ∈ T, q i := by
  unfold numerator
  split <;> simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,smul_eq_mul,count_dot]

theorem Data.num_div (D : Data V T g h) (U : Finset ι) (j : ℤ)
    (q : ι → ℤ) (hq : realVec q ∈ V) : (3 : ℤ) ∣ numerator g h j U ⬝ᵥ q := by
  have := D.cong q hq
  rw [num_dot]
  split <;> omega

theorem Data.at_zero (D : Data V T g h) (hj : j = 1 ∨ j = 2) (hd : Dom V g j T)
    (hpos : ∀ q, Circuit V q → 0 ≤ q → 1 ≤ g ⬝ᵥ q)
    (hq : Circuit V q) (hp : 0 ≤ q) :
    0 ≤ numerator g h j T ⬝ᵥ q ∧ (numerator g h j T ⬝ᵥ q = 0 →
      (∑ i ∈ T, q i) = 3 ∨ (j = 2 ∧ ∑ i ∈ T, q i = 2)) := by
  have := D.res q hq hp
  have := D.one q hq hp
  have := hpos q hq hp
  have := abs_le.mp (D.signed q hq)
  have := D.cong q hq.elementary.mem
  have hle := hd.circuit hq hp
  have ht : 0 ≤ ∑ i ∈ T, q i := sum_nonneg fun i _ ↦ hp i
  have hdv := D.num_div T j q hq.elementary.mem
  rw [num_dot] at hdv ⊢
  have hlow : 3 ≤ g ⬝ᵥ q ∨ ∑ i ∈ T, q i = 0 := by omega
  rcases hj with rfl | rfl <;> norm_num at hdv ⊢ <;>
    by_cases h : (∑ i ∈ T, q i) ≤ 2 <;> omega

theorem Data.first_round (D : Data V T g h) (hj : j = 1 ∨ j = 2) (hd : Dom V g j T)
    (hpos : ∀ q, Circuit V q → 0 ≤ q → 1 ≤ g ⬝ᵥ q)
    (m : ℕ) (hm : Large j m T.card) :
    ∃ P ⊆ T, m ≤ 9 * P.card ∧ ∀ q, Circuit V q → 0 ≤ q →
      3 * (∑ i ∈ P, q i) ≤ numerator g h j P ⬝ᵥ q := by
  let N := numerator g h j T
  have hn (x) (hx : x ∈ V) (hp : 0 ≤ x) : 0 ≤ realVec N ⬝ᵥ x := by
    apply cone_nonneg D.unit.stable (row (realVec N)) _ x hx hp
    intro q hq hq'
    change 0 ≤ realVec N ⬝ᵥ realVec q
    rw [realVec_dot]
    exact_mod_cast (D.at_zero hj hd hpos hq hq').1
  obtain ⟨S,hS⟩ := zero_face V _ hn
  have hs (q) (hq : Circuit V q) (hp : 0 ≤ q) :
      Circuit (inside V S) q ↔ N ⬝ᵥ q = 0 := by
    have hh := hS _ (show 0 ≤ realVec q from fun i ↦ by simpa using hp i)
    rw [realVec_dot,Int.cast_eq_zero,and_iff_right hq.elementary.mem] at hh
    exact ⟨fun h ↦ hh.mp h.elementary.mem,
      fun h ↦ circuit_restrict hq (by simpa using (mem_inside.mp (hh.mpr h)).2)⟩
  obtain ⟨U,hU,hsize,hclear⟩ := clear (T := T) (unit_inside D.unit S) hj
    (fun q hq hp ↦ (D.at_zero hj hd hpos (circuit_inside hq) hp).2
      ((hs q (circuit_inside hq) hp).mp hq)) m hm
  have hround (q) (hq : Circuit V q) (hp : 0 ≤ q) :
      3 * (∑ i ∈ U, q i) ≤ 6 * (numerator g h j U ⬝ᵥ q) := by
    have h1 := (D.at_zero hj hd hpos hq hp).1
    have h2 := D.num_div U j q hq.elementary.mem
    have h3 : N ⬝ᵥ q = 0 → (∑ i ∈ U, q i) < ∑ i ∈ T, q i :=
      fun h ↦ hclear q ((hs q hq hp).mpr h) hp
    have h4 := abs_le.mp (D.signed q hq)
    have h5 := hd.circuit hq hp
    have h6 := sum_le_sum_of_subset_of_nonneg (f := q) hU (fun i _ _ ↦ hp i)
    unfold N at h3
    rw [num_dot] at h1 h2 h3 ⊢
    rcases hj with rfl | rfl <;> norm_num at h1 h2 h3 ⊢ <;> omega
  obtain ⟨P,hP,hc,hbound⟩ := scaled_round D.unit 3 6 (by decide) (by decide)
    _ (D.num_div U j) hround
  refine ⟨P,hP.trans hU,by omega,fun q hq hp ↦ ?_⟩
  have h := hbound q hq hp
  have := sum_le_sum_of_subset_of_nonneg (f := q) hP (fun i _ _ ↦ hp i)
  rw [num_dot] at h ⊢
  split_ifs at * <;> omega

theorem Data.upgrade (D : Data V J g h) (hj : j = 1 ∨ j = 2) (ht : T ⊆ J)
    (hd : Dom V g j T) (m : ℕ) (hm : Large j m T.card) :
    ∃ P ⊆ T, m ≤ 90 * P.card ∧ Dom V g ((j : ℝ) + 1) P := by
  obtain ⟨W,a,b,D',hd',hpos,hpull⟩ := (D.mono ht).descend (by omega : 1 ≤ j) hd
  obtain ⟨U,hU,hsize,hh⟩ := D'.first_round hj hd' hpos m hm
  let r := a - j • countRow U
  have hr (q : ι → ℤ) : r ⬝ᵥ q = a ⬝ᵥ q - j * (∑ i ∈ U, q i) := by
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,count_dot]
  have hround (q) (hq : Circuit W q) (hp : 0 ≤ q) :
      1 * (∑ i ∈ U, q i) ≤ 10 * (r ⬝ᵥ q) := by
    have h := hh q hq hp
    rw [num_dot] at h
    have := abs_le.mp (D'.signed q hq)
    have := D'.res q hq hp
    have := D'.one q hq hp
    have := sum_le_sum_of_subset_of_nonneg (f := q) hU (fun i _ _ ↦ hp i)
    have := hpos q hq hp
    have hlow : 3 ≤ a ⬝ᵥ q ∨ (∑ i ∈ U, q i) ≤ 0 := by omega
    rw [hr]
    rcases hj with rfl | rfl <;> norm_num at h ⊢ <;> by_cases h1 : (∑ i ∈ U, q i) ≤ 1 <;> omega
  obtain ⟨P,hP,hc,hbound⟩ := scaled_round D'.unit 1 10 (by decide) (by decide)
    r (fun _ _ ↦ one_dvd _) hround
  refine ⟨P,hP.trans hU,by omega,hpull P (hP.trans hU) _ ?_⟩
  rw [← Int.cast_one (R := ℝ),← Int.cast_add]
  apply of_circuits D'.unit
  intro q hq hp
  have h := hbound q hq hp
  rw [hr] at h
  have := sum_le_sum_of_subset_of_nonneg (f := q) hP (fun i _ _ ↦ hp i)
  rcases hj with rfl | rfl <;> omega

end Selection
end GroupOptimization.TrimodularIP.Sites
