import TrimodularIP.Linkage.JointTrace

/-! # A minimal subset omitted by every listed cover -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {q : Fin n → ℤ}

def Omits (h : LocalData D F γ I) (J : Finset ι) (d : Fin n → ℝ) (T : Finset ι) :=
  ∀ S k, ListEntry h J d S k → ¬ T ⊆ S

namespace Catalog
variable (C : Catalog h J r)
include C

theorem obstacle (L : ListEntry h J (realVec r) S k) :
    ∃ T ⊆ J \ S, 3 ≤ T.card ∧
      ∀ i ∈ T, ∃ U l, ListEntry h J (realVec r) U l ∧ i ∉ U ∧ T.erase i ⊆ U := by
  have ho : Omits h J (realVec r) (J \ S) := by
    intro U l L' hs
    apply C.no
    refine ⟨S,U,L.sub,L'.sub,L.cover,L'.cover,L.pair,L'.pair,fun i hi ↦ ?_⟩
    by_cases he : i ∈ S
    · exact mem_union_left _ he
    exact mem_union_right _ (hs (mem_sdiff.mpr ⟨hi,he⟩))
  obtain ⟨T,ht,hmin⟩ := exists_min_image ((J \ S).powerset.filter (Omits h J (realVec r)))
    Finset.card ⟨_,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ho⟩⟩
  obtain ⟨ht,hnot⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht
  have hJ := hsub.trans sdiff_subset
  refine ⟨T,hsub,?_,fun i hi ↦ ?_⟩
  · by_contra! hn
    have hp := card_pos.mpr (show T.Nonempty from nonempty_iff_ne_empty.mpr
      (fun he ↦ hnot S k L (he ▸ empty_subset _)))
    rcases show T.card = 1 ∨ T.card = 2 by omega with he|he
    · obtain ⟨i,rfl⟩ := card_eq_one.mp he
      obtain ⟨U,l,L',hi,_⟩ := C.entries (hJ (mem_singleton_self i)) (hJ (mem_singleton_self i))
      exact hnot U l L' (singleton_subset_iff.mpr hi)
    obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp he
    obtain ⟨U,l,L',hi,hj⟩ := C.entries (hJ (show i ∈ _ by simp)) (hJ (show j ∈ _ by simp))
    exact hnot U l L' (insert_subset hi (singleton_subset_iff.mpr hj))
  have hh : ¬ Omits h J (realVec r) (T.erase i) := fun hn ↦
    (card_erase_lt_of_mem hi).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),hn⟩))
  unfold Omits at hh
  push Not at hh
  obtain ⟨U,l,L',hu⟩ := hh
  exact ⟨U,l,L',fun he ↦ hnot U l L' (by
    rw [← insert_erase hi];exact insert_subset he hu),hu⟩

end Catalog

end GroupOptimization.TrimodularIP.Linkage
