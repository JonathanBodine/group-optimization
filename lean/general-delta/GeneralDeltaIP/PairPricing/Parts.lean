import GeneralDeltaIP.PairPricing.Branch
import GeneralDeltaIP.Halving.Label
import GeneralDeltaIP.ThinTransport.Results

/-! # Restriction to the two blocks of a branch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open Finset Matrix Module Cap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {J : Base} {A : Duo J.n} {I : Box J.n} {c x y : Fin J.n → ℤ}
  {u : ∀ d, Fin (A.part d).h → ℤ} {j : Fin J.L.m} {out : Value}

theorem sum_keep {N : ℕ} (A : Duo N) (x : Fin N → ℤ) :
    A.keep false x + A.keep true x = x := by
  ext i
  cases hi : A.side i <;> simp [keep,hi]

theorem Supported.mul_keep {N : ℕ} {A : Duo N} (h : A.Supported)
    (x : Fin N → ℤ) (d : Bool) :
    (A.part d).T *ᵥ A.keep d x = (A.part d).T *ᵥ x := by
  ext i
  simp only [mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  by_cases hj : A.side j = d
  · simp [keep,hj]
  simp [h d i j hj]

theorem Supported.off {N : ℕ} {A : Duo N} {I : Box N} {x : Fin N → ℤ}
    (h : A.Supported) {d e : Bool} (ne : d ≠ e) (hx : (A.box e I).Contains x) :
    (A.part d).T *ᵥ x = 0 := by
  ext i
  simp only [mulVec,dotProduct,Pi.zero_apply]
  apply sum_eq_zero
  intro j _
  by_cases hj : A.side j = d
  · have b := hx j
    have b' : x j = 0 := by
      simp only [box,keep,hj,ite_eq_right ne] at b
      exact le_antisymm b.2 b.1
    simp [b']
  simp [h d i j hj]

theorem Reads.part_ok (support : A.Supported) (read : A.Reads J u)
    (hx : J.feasible I x) (hj : label J.L.γ (A.keep false x) = J.L.e j) (d : Bool) :
    (request J A u j d).feasible (A.box d I) (A.keep d x) := by
  refine ⟨?_,(support.mul_keep x d).trans (read x hx.2.1 d),?_⟩
  · intro i
    simp only [box,keep]
    split
    · exact hx.1 i
    exact ⟨le_rfl,le_rfl⟩
  change label J.L.γ (A.keep d x) = aim J j d
  cases d
  · exact hj
  rw [aim,eq_sub_iff_add_eq,add_comm,← hj,← label_add,sum_keep,hx.2.2]

theorem pieces (support : A.Supported)
    (hx : (request J A u j false).feasible (A.box false I) x)
    (hy : (request J A u j true).feasible (A.box true I) y) :
    I.Contains (x+y) ∧ label J.L.γ (x+y) = J.L.r ∧
    ∀ d, (A.part d).T *ᵥ (x+y) = u d := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have h := hx.1 i
    have k := hy.1 i
    cases e : A.side i <;> simp [box,keep,e] at h k <;> simp only [Pi.add_apply] <;> omega
  · rw [label_add, show label J.L.γ x = J.L.e j from hx.2.2,
      show label J.L.γ y = J.L.r - J.L.e j from hy.2.2,add_sub_cancel]
  intro d
  rw [mulVec_add]
  cases d
  · rw [support.off (by decide : false ≠ true) hy.1,add_zero]
    exact hx.2.1
  rw [support.off (by decide : true ≠ false) hx.1,zero_add]
  exact hy.2.1

theorem Reads.recover (read : A.Reads J u) (space : rowSpace J.T = A.space)
    (ok : ∀ d, (A.part d).T *ᵥ x = u d) (hy : J.T *ᵥ y = J.f) : J.T *ᵥ x = J.f := by
  have diff (d) : (A.part d).T *ᵥ (x-y) = 0 := by
    rw [mulVec_sub,ok,read y hy,sub_self]
  have := int_combined_kernel_mono space.le (diff false) (diff true)
  rwa [mulVec_sub,hy,sub_eq_zero] at this

end GroupOptimization.GeneralDeltaIP.Gain.Duo
