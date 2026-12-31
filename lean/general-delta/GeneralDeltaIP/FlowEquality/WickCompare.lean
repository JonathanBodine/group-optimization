import GeneralDeltaIP.FlowEquality.WickTest
import GeneralDeltaIP.FlowEquality.WickFilter

/-! # Character collisions on a subgroup of visible gains -/

namespace GroupOptimization.GeneralDeltaIP.Flow.Wick

open Finset
open scoped Classical


variable {K G U V J : Type} [Field K] [AddCommGroup G] [Fintype J]

private theorem entry_eq {χ : J → G → K} {B : J → U → U → K}
    {r : U → U → G → Prop} (data : Evaluation χ B r) (L : List U) (i e : J)
    (eq : ∀ g, Paired r L g → χ i g = χ e g) :
    pf (B i) L = pf (B e) L := by
  let w := fun j ↦ (if i = j then (1 : K) else 0) - (if e = j then 1 else 0)
  have lin (f : J → K) : ∑ j, w j * f j = f i - f e := by
    simp [w,sub_mul,sum_sub_distrib,ite_mul]
  by_contra bad
  obtain ⟨g,pair,nz⟩ := filtered data L w (by
    rw [lin (fun j ↦ pf (B j) L)]
    exact sub_ne_zero.mpr bad)
  exact nz (by rw [lin (fun j ↦ χ j g),eq g pair,sub_self])

theorem compare [CharZero K] {χ : J → G → K} {B : J → U → U → K}
    {r : U → U → G → Prop} (data : Evaluation χ B r)
    (zero : ∀ g, g ≠ 0 → ∑ j, χ j g = 0) (e : J) (one : ∀ g, χ e g = 1)
    (H : AddSubgroup G) (a : G) (ha : a ∈ H) (L : List U) (W : V → U)
    (A : J → V → V → K) (side : V → Bool) (h : ℕ) (size : Fintype.card J ≤ h)
    (base : pf (B e) L ≠ 0)
    (law : ∀ j M, pf (B j) (M.map W ++ L) = pf (A j) M * pf (B j) L)
    (support : ∀ M, Test side M → M.length ≤ 4*h →
      ∀ g, Paired r (M.map W ++ L) g → g ∈ H ∧ g ≠ a) :
    ∃ (i : J) (P : List V), (∃ g ∈ H, χ i g ≠ 1) ∧ P.length ≤ 4*h ∧
      ∀ M, Test side M → M.length ≤ 4 → (∀ x ∈ M, Free A P x) →
        pf (A e) M = pf (A i) M := by
  let S := univ.filter fun i ↦ ∃ g ∈ H, χ i g ≠ 1
  let C := univ \ S
  have small : S.card ≤ h := (card_le_univ _).trans size
  have he : e ∉ S := by simp [S,one]
  have card : C.card ≠ 0 := card_ne_zero.mpr ⟨e,mem_sdiff.mpr ⟨mem_univ _,he⟩⟩
  let w := fun j ↦ if j = e then (C.card : K) * pf (B e) L else χ j (-a) * pf (B j) L
  have nz : w e ≠ 0 := by simpa [w] using And.intro card base
  have eq (M : List V) (test : Test side M) (len : M.length ≤ 4*S.card)
      (_ : ∀ x ∈ M, Free A [] x) : ∑ j ∈ insert e S, w j * pf (A j) M = 0 := by
    let D := M.map W ++ L
    have ok := support M test (len.trans (Nat.mul_le_mul_left _ small))
    have z := filterGain χ B r data zero D a (fun m ↦ (ok a m).2 rfl)
    rw [sum_insert he]
    rw [← sum_sdiff (subset_univ S)] at z
    refine Eq.trans ?_ z
    congr 1
    · have ht (i) (hi : i ∈ C) (g : G) (hg : g ∈ H) : χ i g = 1 := by
        by_contra diff
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,g,hg,diff⟩)
      have constant (i) (hi : i ∈ C) : χ i (-a) * pf (B i) D = pf (B e) D := by
        rw [ht i hi _ (H.neg_mem ha),one_mul]
        exact entry_eq data D i e fun g m ↦ (ht i hi g (ok g m).1).trans (one g).symm
      rw [sum_congr rfl constant,sum_const,nsmul_eq_mul]
      simp only [w,ite_true,D,law]
      ring
    · refine sum_congr rfl fun j hj ↦ ?_
      have ne : j ≠ e := fun t ↦ he (t ▸ hj)
      simp [w,ne,D,law]
      ring
  obtain ⟨i,hi,P,len,ok⟩ := eliminate (B := A) (side := side) e S w [] he nz eq
  exact ⟨i,P,(mem_filter.mp hi).2,by simp only [List.length_nil] at len; omega,ok⟩

end GroupOptimization.GeneralDeltaIP.Flow.Wick
