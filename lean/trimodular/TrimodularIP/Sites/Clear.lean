import TrimodularIP.Sites.Independent

/-!
# Lemma 5.5, clearing the equality face

We keep inactive marks in the index set and round two thirds of the
full mark row directly on the positive support. The first inequality
is also useful when the set of marked positions is empty.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Selection

variable {g h q : ι → ℤ} {J T U : Finset ι} {j : ℤ}

def countRow (T : Finset ι) : ι → ℤ := fun i ↦ if i ∈ T then 1 else 0

theorem count_dot (T : Finset ι) (q : ι → ℤ) :
    countRow T ⬝ᵥ q = ∑ i ∈ T, q i := by simp [countRow,dotProduct,ite_mul]

omit [Fintype ι] in
theorem count_real (T : Finset ι) : realVec (countRow T) = marks T := by
  ext i
  simp [marks,countRow]

theorem mark_congr (hv : UnitSpace V)
    (h3 : ∀ q, Circuit V q → 0 ≤ q → ∑ i ∈ T, q i = 3) :
    ∃ P ⊆ T, 2 * T.card ≤ 3 * P.card ∧ ∀ q, Circuit V q → 0 ≤ q → ∑ i ∈ P, q i ≤ 2 := by
  obtain ⟨x,hx,hp,hcover⟩ := cover V
  let W := inside V (support x)
  have hw := unit_inside hv (support x)
  let b := ((2:ℝ)/3) • marks T
  have hi : IntegralOn W b := by
    intro q hq
    obtain ⟨hm,hs⟩ := mem_inside.mp hq
    have hdiv : (3 : ℤ) ∣ countRow T ⬝ᵥ q := by
      apply fromSupportedPositive hv hx hp hm (by simpa using hs) (G := neutral 3 (countRow T))
      intro r hr hn _
      change (↑(3 : ℕ) : ℤ) ∣ countRow T ⬝ᵥ r
      rw [count_dot,h3 r hr hn]
      decide
    obtain ⟨k,hk⟩ := hdiv
    refine ⟨2*k,?_⟩
    unfold b
    rw [smul_dotProduct,smul_eq_mul,← count_real,realVec_dot,hk]
    push_cast
    ring
  have hb (x) (_ : x ∈ W) (_ : 0 ≤ x) : ((2:ℝ)/3) * ∑ i ∈ T, x i ≤ b ⬝ᵥ x := by
    rw [smul_dotProduct,smul_eq_mul,marks_dot]
  obtain ⟨P,hp,hsize,hdom⟩ := domination_rounding hw hw.dual hi T
    (by norm_num : 0 ≤ (2:ℝ)/3) (by norm_num) hb
  refine ⟨P,hp,?_,fun q hq hn ↦ ?_⟩
  · exact_mod_cast (show (2:ℝ) * T.card ≤ 3 * P.card by linarith)
  have hn' : 0 ≤ realVec q := fun i ↦ by simpa using hn i
  have hq' := mem_inside.mpr ⟨hq.elementary.mem,hcover _ hq.elementary.mem hn'⟩
  have hh := hdom _ hq' hn'
  rw [smul_dotProduct, smul_eq_mul, ← count_real, realVec_dot, count_dot,h3 q hq hn] at hh
  simp only [realVec_apply] at hh
  exact_mod_cast (show ∑ i ∈ P, (q i : ℝ) ≤ 2 by linarith)

theorem clear_pair_free (hv : UnitSpace V) (hU : U ⊆ T)
    (h3 : ∀ q, Circuit V q → 0 ≤ q → (∑ i ∈ U, q i) = (∑ i ∈ T, q i) →
      ∑ i ∈ T, q i = 3) :
    ∃ P ⊆ U, 2 * U.card ≤ 3 * P.card ∧
      ∀ q, Circuit V q → 0 ≤ q → (∑ i ∈ P, q i) < ∑ i ∈ T, q i := by
  have hn (x) (_ : x ∈ V) (hp : 0 ≤ x) : 0 ≤ (marks T - marks U) ⬝ᵥ x := by
    rw [sub_dotProduct,marks_dot,marks_dot,sub_nonneg]
    exact sum_le_sum_of_subset_of_nonneg hU (fun i _ _ ↦ hp i)
  obtain ⟨S,hS⟩ := zero_face V _ hn
  have hh (q : ι → ℤ) (hq : realVec q ∈ V) (hp : 0 ≤ q) :
      realVec q ∈ inside V S ↔ (∑ i ∈ U, q i) = ∑ i ∈ T, q i := by
    rw [hS _ (fun i ↦ by simpa using hp i), and_iff_right hq,sub_dotProduct,
      sub_eq_zero,← count_real,← count_real,realVec_dot,realVec_dot,Int.cast_inj,count_dot,count_dot]
    exact eq_comm
  have hs (q) (hq : Circuit (inside V S) q) (hp : 0 ≤ q) : ∑ i ∈ U, q i = 3 := by
    have hm := (hh q (circuit_inside hq).elementary.mem hp).mp hq.elementary.mem
    exact hm.trans (h3 q (circuit_inside hq) hp hm)
  obtain ⟨P,hP,hsize,hbound⟩ := mark_congr (unit_inside hv S) hs
  refine ⟨P,hP,hsize,fun q hq hp ↦ ?_⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := q) hP (fun i _ _ ↦ hp i)
  have h2 := sum_le_sum_of_subset_of_nonneg (f := q) hU (fun i _ _ ↦ hp i)
  by_contra! h
  have he : (∑ i ∈ U, q i) = ∑ i ∈ T, q i := by omega
  have hq' := circuit_restrict hq (S := S) (by
    simpa using (mem_inside.mp ((hh q hq.elementary.mem hp).mpr he)).2)
  have := hbound q hq' hp
  have := h3 q hq hp he
  omega

def Large (j : ℤ) (m n : ℕ) : Prop := if j = 1 then m ≤ n else m ^ 3 ≤ n

theorem clear (hv : UnitSpace V) (hj : j = 1 ∨ j = 2)
    (h3 : ∀ q, Circuit V q → 0 ≤ q → (∑ i ∈ T, q i) = 3 ∨ (j = 2 ∧ ∑ i ∈ T, q i = 2))
    (m : ℕ) (hm : Large j m T.card) :
    ∃ P ⊆ T, 2 * m ≤ 3 * P.card ∧
      ∀ q, Circuit V q → 0 ≤ q → (∑ i ∈ P, q i) < ∑ i ∈ T, q i := by
  rcases hj with rfl | rfl
  · obtain ⟨P,hP,hsize,hbound⟩ := mark_congr (T := T) hv (fun q hq hp ↦ by
      have := h3 q hq hp; omega)
    simp only [Large,ite_true] at hm
    refine ⟨P,hP,by omega,fun q hq hp ↦ ?_⟩
    have := h3 q hq hp
    have := hbound q hq hp
    omega
  · obtain ⟨U,hU,hsize,hfree⟩ := pair_free hv (T := T) (fun q hq hp ↦ by
      have := h3 q hq hp; omega) m (by simpa [Large] using hm)
    obtain ⟨P,hP,hsize',hbound⟩ := clear_pair_free hv hU (fun q hq hp he ↦ by
      have := h3 q hq hp
      have := hfree q hq hp he
      omega)
    exact ⟨P,hP.trans hU,by omega,hbound⟩

end Selection
end GroupOptimization.TrimodularIP.Sites
