import TrimodularIP.Sites.ShiftData

/-! # Transporting and lifting subcollections of signed slacks -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Sites

open Circuits Representatives Matrix Finset Function
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}

namespace Projection

variable {κ : Type} {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ f H Y : Fin n → ℤ} {I J : Finset ι}
  {M η : ℝ}

variable {S U : Finset ι} {i j : ι} {r : Fin n → ℤ} {x y : Fin n → ℝ}

variable [Fintype κ] {q t : Index ι κ → ℤ} {P : Form n}

open GroupOptimization.TrimodularIP.Positive

variable {v d : Fin n → ℝ} {p l : ι} {a : ι ⊕ κ} {z : ι ⊕ κ → ℤ}

variable {h : LocalData D F γ I} {u w : ι → ℝ}

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' : Finset ι'} {μ : Fin n → ℝ}

namespace SitesMap
variable (s : SitesMap D F D' F' v I I')
include s

theorem pull_support (hq : 0 ≤ q) :
    ∃ (b : Index ι' κ' → ℤ) (f : Index ι κ → Index ι' κ'), 0 ≤ b ∧
      (∀ x, slack D' F' b x = slack D F q (s.point x)) ∧
      ∀ a, b a ≠ 0 → ∃ i, q i ≠ 0 ∧ f i = a ∧ ∀ x, slack D' F' (atom a) x = slack D F (atom i) (s.point x) := by
  choose f hf using s.backward
  let b : Index ι' κ' → ℤ := ∑ i, q i • atom (f i)
  have ht (a) : b a = ∑ i, if a = f i then q i else 0 := by
    simp [b,atom,Pi.single_apply]
  refine ⟨b,f,fun a ↦ ?_,fun x ↦ ?_,fun a ha ↦ ?_⟩
  · rw [ht]
    exact sum_nonneg fun i _ ↦ by split; exact hq i; exact le_rfl
  · rw [slack_sum,slack_sum D F]
    simp only [realVec_apply,ht,Int.cast_sum,apply_ite Int.cast,Int.cast_zero,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ by simp [Change.point,hf]
  by_contra! hn
  apply ha
  rw [ht]
  refine sum_eq_zero fun i _ ↦ ?_
  split
  · rename_i e
    subst a
    by_contra hne
    obtain ⟨x,hx⟩ := hn i hne rfl
    exact hx (hf i x).symm
  rfl

theorem pull_orth {b : Index ι' κ' → ℤ}
    (he : ∀ x, slack D' F' b x = slack D F q (s.point x))
    (hq : Cancellation D F I q) :
    realVec b ∈ orth (freeSpace D' F' I') := by
  rintro _ ⟨x,hx,rfl⟩
  change reading D' F' b x = 0
  have hr : reading D F q (s.point x) = reading D F q (s.point 0) := by
    refine same hq fun i hi ↦ ?_
    let j : I := ⟨i,hi⟩
    rw [← s.site x j,← s.site 0 j,mem_kernel.mp hx _ (s.e j).property,mulVec_zero]
    rfl
  have h1 := he x
  have h0 := he 0
  unfold slack at h1 h0
  rw [show reading D' F' b 0 = 0 by simp [reading]] at h0
  linarith

theorem push_orth {b : Index ι' κ' → ℤ}
    (he : ∀ x, slack D' F' b x = slack D F q (s.point x))
    (hb : Cancellation D' F' I' b) : realVec q ∈ orth (freeSpace D F I) := by
  rintro _ ⟨x,hx,rfl⟩
  change reading D F q x = 0
  obtain ⟨u,hu⟩ := s.onto x
  obtain ⟨w,hw⟩ := s.onto 0
  have hr : reading D' F' b u = reading D' F' b w := by
    refine same hb fun i hi ↦ ?_
    obtain ⟨j,hj⟩ := s.e.surjective ⟨i,hi⟩
    have ht : (realMat D' *ᵥ u) (s.e j).val = (realMat D' *ᵥ w) (s.e j).val := by
      rw [s.site,s.site,hu,hw,mem_kernel.mp hx _ j.property,mulVec_zero]
      rfl
    rw [hj] at ht
    exact ht
  have h1 := he u
  have h0 := he w
  rw [hu] at h1
  rw [hw] at h0
  unfold slack at h1 h0
  rw [show reading D F q 0 = 0 by simp [reading]] at h0
  linarith

theorem subsum (h' : LocalData D' F' γ' I') {b : Index ι' κ' → ℤ}
    (hb : Cancellation D' F' I' b)
    (f : Index ι κ → Index ι' κ')
    (hs : ∀ a, b a ≠ 0 → ∃ i, q i ≠ 0 ∧ f i = a ∧ ∀ x,
      slack D' F' (atom a) x = slack D F (atom i) (s.point x)) :
    ∃ t, (∀ a, t a = 0 ∨ t a = 1) ∧ (∀ a, t a ≠ 0 → q a ≠ 0) ∧
      ∀ x, slack D' F' b x = slack D F t (s.point x) := by
  let W := univ.filter fun a ↦ b a ≠ 0
  choose g hg hs' he using fun j : W ↦ hs j.val (mem_filter.mp j.property).2
  have hinj : Injective g := by
    intro i j hij
    exact Subtype.ext ((hs' i).symm.trans ((congrArg f hij).trans (hs' j)))
  let S := univ.image g
  let t : Index ι κ → ℤ := fun i ↦ if i ∈ S then 1 else 0
  refine ⟨t,fun i ↦ by unfold t;split <;> simp,fun i hi ↦ ?_,fun x ↦ ?_⟩
  · have hi' : i ∈ S := by by_contra hn; exact hi (ite_eq_right hn)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    exact hg j
  rw [slack_sum,slack_sum D F]
  have hW (i) : realVec b i = if i ∈ W then 1 else 0 := by
    rcases binary h' hb i with e|e <;> simp [W,e]
  have ht (i) : realVec t i = if i ∈ S then 1 else 0 := by simp [t]
  simp only [hW,ht,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [show S = univ.image g from rfl,sum_image hinj.injOn,
    Finset.sum_subtype W (p := fun i ↦ i ∈ W) (fun _ ↦ Iff.rfl)]
  exact sum_congr rfl fun i _ ↦ he i x

end SitesMap

end Projection
end GroupOptimization.TrimodularIP.Sites
