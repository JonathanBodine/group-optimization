import TrimodularIP.Linkage.Obstacle

/-! # Lemma 6.9. Two covers at a crossing -/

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

set_option maxHeartbeats 600000 in
theorem Catalog.impossible (C : Catalog h J r) : False := by
  obtain ⟨S,k,L⟩ := C.start
  obtain ⟨T,ht,h₃,he⟩ := C.obstacle L
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq h₃
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
  have ha := hu (show a ∈ _ by simp)
  have hb := hu (show b ∈ _ by simp)
  have hc := hu (show c ∈ _ by simp)
  obtain ⟨A,p,Lp,na,hs⟩ := he _ ha
  obtain ⟨B,q,Lq,nb,ht'⟩ := he _ hb
  obtain ⟨E,v,Lv,nc,hw⟩ := he _ hc
  obtain ⟨ha',ha''⟩ := mem_sdiff.mp (ht ha)
  obtain ⟨hb',hb''⟩ := mem_sdiff.mp (ht hb)
  obtain ⟨hc',hc''⟩ := mem_sdiff.mp (ht hc)
  obtain ⟨u,hj,hread⟩ := C.joint_trace
  have bd := Caps.centeredMinor h.rows hj ![p,q,v,k]
    ![some ⟨a,ha'⟩,some ⟨b,hb'⟩,some ⟨c,hc'⟩,none]
  norm_num [Caps.det4,Matrix.det_fin_three,attachDir,hread _ _ Lp,hread _ _ Lq,hread _ _ Lv,
    hread _ _ L,Lp.first,Lq.first,Lv.first,L.first,na,nb,nc,ha'',hb'',hc'',
    hs (mem_erase.mpr ⟨hab.symm,hb⟩),hs (mem_erase.mpr ⟨hac.symm,hc⟩),
    ht' (mem_erase.mpr ⟨hab,ha⟩),ht' (mem_erase.mpr ⟨hbc.symm,hc⟩),
    hw (mem_erase.mpr ⟨hac,ha⟩),hw (mem_erase.mpr ⟨hbc,hb⟩)] at bd

theorem two_covers (h : LocalData D F γ I) (hex : Excludes D F γ)
    (hJ : J ⊆ I) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j)
    (hc : Crossing D F I i j x y d) (ht : CrossingCase D F I J d) :
    TwoCovers h J := by
  obtain ⟨_,r,hr,rfl,_⟩ := hc.edge h
  obtain ⟨S,k,L,_⟩ := listed h hex hr hc.incident.kernel hJ ht hi hj hne
    (hc.forced h (hJ hi) (hJ hj) hne)
  by_contra hn
  exact Catalog.impossible ⟨hex,hJ,hr,hc.incident.kernel,ht,⟨S,k,L⟩,hn⟩

variable {μ : Fin n → ℝ}

theorem covered_weight (G : Global h μ) (hc : Covered h S) (hp : ContainsPair h S) :
    wt D S μ ≤ (wt D I μ + 1)/3 := by
  obtain ⟨hs,t,ht,hb,he⟩ := (covered_def h S).mp hc
  have hsub : S ⊆ positiveSet h t := fun j hj ↦ mem_filter.mpr ⟨hs hj,he _ hj⟩
  obtain ⟨i,hi,j,hj,_,hn⟩ := hp
  refine le_trans ?_ (cover_weight G ht hb (hsub hi) (hsub hj) hn)
  rw [wt_eval,wt_eval]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ (G.common.feasible.1 j).1)

theorem crossing_bound (G : Global h μ) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hc : Crossing D F I i j x y d) (ht : CrossingCase D F I I d) :
    wt D I μ ≤ 2 := by
  obtain ⟨S,T,hs,ht,hS,hT,hp,hq,hsub⟩ := two_covers h G.excludes Subset.rfl hi hj hne hc ht
  have he := Subset.antisymm (union_subset hs ht) hsub
  have hw : wt D I μ + wt D (S ∩ T) μ = wt D S μ + wt D T μ := by
    rw [← he,wt_eval,wt_eval,wt_eval,wt_eval]
    exact sum_union_inter
  have hn : 0 ≤ wt D (S ∩ T) μ := by
    rw [wt_eval]
    exact sum_nonneg fun j _ ↦ (G.common.feasible.1 j).1
  linarith [covered_weight G hS hp,covered_weight G hT hq]

end GroupOptimization.TrimodularIP.Linkage
