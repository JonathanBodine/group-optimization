import TrimodularIP.Sites.Free

/-! # Lemma 5.7(b), a nonempty fiber of target residue has an integral point -/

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

def Feasible (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I : Finset ι) (x : ι → ℝ) : Prop :=
  ∃ y, InQ3 D F y ∧ ∀ i ∈ I, (realMat D *ᵥ y) i = x i

def Excludes (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (γ : Fin n → ℤ) :=
  ∀ r, InQ3 D F (realVec r) → ¬ TargetResidue γ r

def bit (J : Finset ι) (i : ι) : ℝ := if i ∈ J then 1 else 0

theorem section_exists (h : LocalData D F γ I) (hJ : J ⊆ I) :
    ∃ r : Fin n → ℤ, (∀ i ∈ I, (realMat D *ᵥ realVec r) i = bit J i) ∧
      (∑ i ∈ I, (D *ᵥ r) i) = (J.card : ℤ) := by
  choose! u _ hu hu' using h.lifts
  let r := ∑ j ∈ J, u j
  have hr (i) (hi : i ∈ I) : (D *ᵥ r) i = if i ∈ J then 1 else 0 := by
    simp only [r,mulVec_sum,Finset.sum_apply]
    by_cases hj : i ∈ J
    · rw [ite_eq_left hj,sum_eq_single_of_mem i hj,hu i hi]
      exact fun j hj hne ↦ hu' j (hJ hj) i hi (Ne.symm hne)
    · rw [ite_eq_right hj]
      exact sum_eq_zero fun j hj' ↦ hu' j (hJ hj') i hi (fun e ↦ hj (e.symm ▸ hj'))
  refine ⟨r,fun i hi ↦ ?_,?_⟩
  · rw [← realVec_mulVec,realVec_apply,hr i hi]
    simp [bit]
  · have he : I.filter (· ∈ J) = J := by ext i; simp [and_iff_right_of_imp (show i ∈ J → i ∈ I from fun hi ↦ hJ hi)]
    rw [sum_congr rfl hr,← sum_filter,he]
    simp

theorem integral_slack (h : LocalData D F γ I) {r : Fin n → ℤ}
    (ht : TargetResidue γ r) (a : Index ι κ) :
    ∃ z : ℤ, rhs a - (rows D F *ᵥ realVec r) a = (z : ℝ) := by
  rw [eval]
  rcases a with ⟨i|i,b⟩
  · have he : (stacked D F *ᵥ realVec r) (.inl i) = ((D *ᵥ r) i : ℝ) :=
      congrFun (realVec_mulVec D r).symm i
    rw [he]
    cases b
    · exact ⟨(D *ᵥ r) i,by simp [rhs]⟩
    · exact ⟨1-(D *ᵥ r) i,by simp [rhs]⟩
  obtain ⟨k,hk⟩ := ht
  have he : γ ⬝ᵥ r = 2 + 3*k := by omega
  obtain ⟨t,ht⟩ := residue_eval h.rows.rounding r i
  rw [he] at ht
  push_cast at ht
  change 3 * (stacked D F *ᵥ realVec r) (.inr i) = _ at ht
  cases b
  · exact ⟨1+k+t,by simp [rhs];linarith⟩
  · exact ⟨-(k+t),by simp [rhs];linarith⟩

variable [Fintype κ]

theorem target_fiber (h : LocalData D F γ I) {r : Fin n → ℤ} (ht : TargetResidue γ r)
    (hx : Feasible D F I (realMat D *ᵥ realVec r)) :
    ∃ w, InQ3 D F (realVec w) ∧ TargetResidue γ w ∧
      ∀ i ∈ I, (D *ᵥ w) i = (D *ᵥ r) i := by
  obtain ⟨y,hy,hx⟩ := hx
  let A := rows D F
  have hk : y - realVec r ∈ kernel D I := by
    rw [mem_kernel]
    intro i hi
    rw [mulVec_sub,Pi.sub_apply,hx i hi,sub_self]
  obtain ⟨z,⟨v,hv,he⟩,hz,_⟩ := (free_unit h).round
    (show A *ᵥ (y - realVec r) ∈ freeSpace D F I from ⟨_,hk,rfl⟩) 0
  change A *ᵥ v = realVec z at he
  choose j hj using h.rows.identityRows
  let t : Fin n → ℤ := fun i ↦ z (.inl (j i),true)
  have ht' : v = realVec t := funext fun i ↦ (hj i v).symm.trans
    (congrFun he (.inl (j i),true))
  subst v
  have hi (i) (hi : i ∈ I) : (D *ᵥ (t+r)) i = (D *ᵥ r) i := by
    have hz := mem_kernel.mp hv i hi
    rw [← realVec_mulVec] at hz
    rw [mulVec_add,Pi.add_apply,show (D *ᵥ t) i = 0 by simpa using hz,zero_add]
  refine ⟨t+r,?_,?_,hi⟩
  · rw [slab_iff,realVecAdd,mulVec_add]
    intro a
    obtain ⟨k,hk⟩ := integral_slack h ht a
    have hle : (A *ᵥ (y - realVec r)) a ≤ (k : ℝ) := by
      rw [mulVec_sub,Pi.sub_apply,← hk]
      exact sub_le_sub ((slab_iff D F y).mp hy a) le_rfl
    have hb : z a ≤ k := (hz a).2.trans (Int.ceil_le.mpr hle)
    change (A *ᵥ realVec t) a + _ ≤ _
    rw [he,realVec_apply]
    exact add_le_of_le_sub_right ((Int.cast_le.mpr hb).trans_eq hk.symm)
  · have h1 := h.character r
    have h2 := h.character (t+r)
    rw [sum_congr rfl hi] at h2
    have hg := dvd_sub h1 h2
    rw [sub_sub_sub_cancel_left] at hg
    unfold TargetResidue at *
    exact (sub_add_sub_cancel _ _ _ : γ ⬝ᵥ (t+r) - γ ⬝ᵥ r + (γ ⬝ᵥ r - 2) = _ ) ▸ dvd_add hg ht

theorem indicator_excluded (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hJ : J ⊆ I) (hc : J.card % 3 = 2) : ¬ Feasible D F I (bit J) := by
  obtain ⟨r,hr,he⟩ := section_exists h hJ
  have ht : TargetResidue γ r := by
    have := h.character r
    rw [he] at this
    unfold TargetResidue
    omega
  rintro ⟨y,hy,hx⟩
  obtain ⟨w,hw,ht',_⟩ := target_fiber h ht
    ⟨y,hy,fun i hi ↦ (hx i hi).trans (hr i hi).symm⟩
  exact hex w hw ht'

end Projection
end GroupOptimization.TrimodularIP.Sites
