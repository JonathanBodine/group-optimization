import TrimodularIP.Representatives.Coloring

/-!
# Listing the positive internal circuits (§4, before Lemma 4.3)

Any internal indicator of size p contains a conformal positive circuit.
Its size is already p by (C1) and (C2), so its support exhausts the
indicator. For a matrix kernel the test only sums the selected columns.
-/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits
open scoped Classical

variable {ι κ : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I J : Finset ι} {p : ℕ} {r q : ι → ℤ}

theorem indicator_kernel_iff (T : Matrix κ ι ℤ) (J : Finset ι) :
    T *ᵥ indicatorRow J = 0 ↔ ∀ i, ∑ j ∈ J, T i j = 0 := by
  simp only [funext_iff,mulVec,Pi.zero_apply]
  exact forall_congr' fun i ↦ by rw [dotProduct_comm,indicator_dot]

namespace ColoringSetup

variable (s : ColoringSetup V I p r)
include s

theorem positive_indicator (hq : Circuit (inside V I) q) (hn : 0 ≤ q) :
    ∃ J : Finset ι, J ⊆ I ∧ J.card = p ∧ q = indicatorRow J := by
  let J := I.filter fun i ↦ q i ≠ 0
  have sub : J ⊆ I := filter_subset _ _
  have he : q = indicatorRow J := by
    funext i
    by_cases hi : q i = 0
    · simp [indicatorRow,J,hi]
    have hs : support q ⊆ (I : Set ι) := by simpa using (mem_inside.mp hq.elementary.mem).2
    have hm : i ∈ J := mem_filter.mpr ⟨hs hi,hi⟩
    have hb := abs_le.mp (s.unit.unit _ (circuit_inside hq) i)
    have hp : 0 ≤ q i := hn i
    rw [indicatorRow,ite_eq_left hm]
    omega
  refine ⟨J,sub,?_,he⟩
  have hsum := s.size hq hn
  rw [he,← sum_subset sub (f := indicatorRow J)
    (fun i _ hi ↦ by simp [indicatorRow,hi])] at hsum
  have hval : ∑ i ∈ J, indicatorRow J i = ∑ _i ∈ J, (1:ℤ) :=
    sum_congr rfl fun i hi ↦ ite_eq_left hi
  rw [hval,sum_const,nsmul_eq_mul,mul_one] at hsum
  exact_mod_cast hsum

theorem indicator_circuit (hc : J.card = p) (hj : realVec (indicatorRow J) ∈ inside V I) :
    Circuit (inside V I) (indicatorRow J) ∧ 0 ≤ indicatorRow J := by
  obtain ⟨i,hi⟩ := card_pos.mp (hc.trans_gt s.pos)
  have hn : 0 ≤ realVec (indicatorRow J) := by
    intro k
    simp only [Pi.zero_apply,realVec_apply,indicatorRow]
    split <;> norm_num
  obtain ⟨a,ha,hc',_⟩ := conformalAt (unit_inside s.unit I).stable hj
    (i := i) (by simp [indicatorRow,hi])
  have hp := nonneg_of_conforms hn hc'
  obtain ⟨K,_,hk,rfl⟩ := s.positive_indicator ha hp
  have sub : K ⊆ J := by
    intro k h
    by_contra he
    have hz := (hc' k).1 (by simp [indicatorRow,he])
    simp [indicatorRow,h] at hz
  have eq := eq_of_subset_of_card_le sub (hc.trans hk.symm).le
  exact eq ▸ (show Circuit (inside V I) (indicatorRow K) ∧ 0 ≤ indicatorRow K from ⟨ha,hp⟩)

theorem indicator_iff (q : ι → ℤ) :
    Circuit (inside V I) q ∧ 0 ≤ q ↔
      ∃ J : Finset ι, J ⊆ I ∧ J.card = p ∧ realVec (indicatorRow J) ∈ V ∧ q = indicatorRow J := by
  constructor
  · rintro ⟨hq,hn⟩
    obtain ⟨J,hj,hc,rfl⟩ := s.positive_indicator hq hn
    exact ⟨J,hj,hc,(mem_inside.mp hq.elementary.mem).1,rfl⟩
  rintro ⟨J,hj,hc,hv,rfl⟩
  refine s.indicator_circuit hc (mem_inside.mpr ⟨hv,?_⟩)
  intro i hi
  apply hj
  by_contra he
  exact hi (by simp [indicatorRow,he])

omit s in
theorem matrix_indicator_iff {T : Matrix κ ι ℤ} (s : ColoringSetup (null T) I p r)
    (q : ι → ℤ) :
    Circuit (inside (null T) I) q ∧ 0 ≤ q ↔
      ∃ J : Finset ι, J ⊆ I ∧ J.card = p ∧ (∀ i, ∑ j ∈ J, T i j = 0) ∧
        q = indicatorRow J := by
  simp only [s.indicator_iff,mem_null,indicator_kernel_iff]

end ColoringSetup
end GroupOptimization.TrimodularIP.Representatives
