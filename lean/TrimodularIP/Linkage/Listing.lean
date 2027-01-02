import TrimodularIP.Linkage.Same

/-! # Maximal covers on a prescribed set of sites at a crossing -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


variable [Fintype κ]

def ContainsPair (h : LocalData D F γ I) (S : Finset ι) :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ¬ Hit h {i,j}

def MaxCover (h : LocalData D F γ I) (J S : Finset ι) :=
  S ⊆ J ∧ Covered h S ∧ ∀ a ∈ J, a ∉ S → ¬ Covered h (insert a S)

theorem extend_cover (h : LocalData D F γ I) (hs : S ⊆ J) (hc : Covered h S) :
    ∃ T, S ⊆ T ∧ MaxCover h J T := by
  let U := J.powerset.filter fun T ↦ S ⊆ T ∧ Covered h T
  have hn : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr hs,Subset.rfl,hc⟩
  obtain ⟨T,ht,hmax⟩ := exists_max_image U Finset.card ⟨S,hn⟩
  obtain ⟨ht,hs',hc'⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp ht
  refine ⟨T,hs',hsub,hc',fun a ha ha' he ↦ ?_⟩
  have hle := hmax (insert a T) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha hsub),hs'.trans (subset_insert _ _),he⟩)
  rw [card_insert_of_notMem ha'] at hle
  omega

def TwoCovers (h : LocalData D F γ I) (J : Finset ι) :=
  ∃ S T, S ⊆ J ∧ T ⊆ J ∧ Covered h S ∧ Covered h T ∧
    ContainsPair h S ∧ ContainsPair h T ∧ J ⊆ S ∪ T

structure ListEntry (h : LocalData D F γ I) (J : Finset ι) (d : Fin n → ℝ)
    (S : Finset ι) (k : κ) : Prop where
  sub : S ⊆ J
  cover : Covered h S
  pair : ContainsPair h S
  first : centered F k d = -1
  data : ∃ l, centered F l d = -1 ∧ Free D I (centered F k - centered F l) ∧
    (∀ a ∈ S, Lower D I (centered F k - centered F l) a 1) ∧
    ∀ a ∈ J, a ∉ S → UnitMin D I (centered F k - centered F l) a (-1)
  clear : ∀ b ∈ S, ∀ c ∈ S, ∀ a ∈ J, ¬ Projection.Marked D I {b,c,a}

def CrossingCase (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ)
    (I J : Finset ι) (d : Fin n → ℝ) :=
  NoMulti D I J ∨ ∃ m, centered F m d = 1

theorem listed (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hr : PositionRay D r) (he : realVec r ∈ kernel D I)
    (hJ : J ⊆ I) (hc : CrossingCase D F I J (realVec r))
    (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) (hf : Forced D F I (realVec r) i j) :
    ∃ S k, ListEntry h J (realVec r) S k ∧ i ∈ S ∧ j ∈ S := by
  have hu : ¬ Hit h {i,j} := fun ht ↦ hf.1 (hit_single h ht)
  have hp := (hit_or_cover h hex (hJ hi) (hJ hj) hne).resolve_left hu
  obtain ⟨S,hs,hsub,hcov,hmax⟩ := extend_cover h
    (insert_subset hi (singleton_subset_iff.mpr hj)) hp
  obtain ⟨P,hp,hfree,hpos⟩ := cover_form h hcov
  have hi' := hs (mem_insert_self _ _)
  have hj' := hs (mem_insert_of_mem (mem_singleton_self j))
  obtain ⟨k,l,rfl,hk,hl⟩ := hf.2 _ hp hfree (hpos _ hi') (hpos _ hj')
  refine ⟨S,k,⟨hsub,hcov,⟨i,hi',j,hj',hne,hu⟩,hk,⟨l,hl,hfree,hpos,?_⟩,?_⟩,hi',hj'⟩
  · rcases hc with hm|⟨m,hm⟩
    · intro a ha ha'
      exact diff_negative h (hJ ha) hfree (local_sign h hex hcov.1 hi' hj' hu hfree hpos
        (hJ ha) (hmax _ ha ha') (fun _ hr hs ↦ hm _ hr (hs.trans (insert_subset ha hsub))))
    exact (same_difference h hex hr he hk hl hm hsub hJ hi' hj' hu hfree hpos hmax).2.1
  rcases hc with hm|⟨m,hm⟩
  · rintro b hb c hc a ha ⟨h₃,q,hq,hq'⟩
    have ht := hm _ hq (hq'.subset.trans
      (insert_subset (hsub hb) (insert_subset (hsub hc) (singleton_subset_iff.mpr ha))))
    rw [hq',h₃] at ht
    omega
  exact (same_difference h hex hr he hk hl hm hsub hJ hi' hj' hu hfree hpos hmax).2.2

variable {h : LocalData D F γ I} {q : Fin n → ℤ}

namespace ListEntry
variable (L : ListEntry h J d S k)
include L

theorem omitted (hn : ¬ TwoCovers h J) : ∃ j ∈ J, j ∉ S := by
  by_contra! hs
  exact hn ⟨S,S,L.sub,L.sub,L.cover,L.cover,L.pair,L.pair,fun i hi ↦ mem_union_left _ (hs i hi)⟩

theorem negative_partner (hr : PositionRay D q) (he : realVec q ∈ kernel D I)
    (hk : centered F k (realVec q) = -1) (hJ : J ⊆ I)
    (hex : Excludes D F γ) (hi : i ∈ S) (hj : j ∈ J) (hj' : j ∉ S) :
    Forced D F I (realVec q) i j := by
  obtain ⟨l,_,hf,hp,hneg⟩ := L.data
  have hnon := hf (realVec q) ⟨hr.nonneg,fun i hi ↦ by rw [mem_kernel.mp he i hi];simp [bit]⟩
  rw [LinearMap.sub_apply,hk] at hnon
  have hl : centered F l (realVec q) = -1 := by
    change -(F *ᵥ realVec q) l = _
    change 0 ≤ -1 - -(F *ᵥ realVec q) l at hnon
    linarith [abs_le.mp (h.rows.loose_le hr l)]
  obtain ⟨_,t,ht,ht'⟩ := hneg _ hj hj'
  obtain ⟨x,y,hc⟩ := match_crossing h (no_two h hex) (L.cover.1 hi) (hJ hj) hf rfl (hp _ hi)
    ⟨t,ht,rfl⟩ (by rw [ht'];norm_num) hr he hk hl
  exact hc.forced h (L.cover.1 hi) (hJ hj) (by rintro rfl;contradiction)

theorem universal (hi : i ∈ S) : Universal D I (centered F k) i := by
  obtain ⟨_,_,_,hp,_⟩ := L.data
  exact diff_universal h (hp _ hi)

theorem outside (hi : i ∈ J) (hi' : i ∉ S) : ¬ Universal D I (centered F k) i := by
  obtain ⟨_,_,_,_,hn⟩ := L.data
  exact negative_miss h (hn i hi hi')

end ListEntry

end GroupOptimization.TrimodularIP.Linkage
