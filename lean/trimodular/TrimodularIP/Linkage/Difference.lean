import TrimodularIP.Linkage.Double

/-! # Maximal covers with a difference certificate are uniformly small -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}

variable [Fintype κ] {h : LocalData D F γ I} {μ : Fin n → ℝ}

theorem proper (G : Global h μ) (hw : 2 < wt D I μ) (hc : Covered h S) (hp : ContainsPair h S) :
    ∃ i ∈ I, i ∉ S := by
  by_contra! hin
  have he : S = I := Subset.antisymm hc.1 hin
  have hle := covered_weight G hc hp
  rw [he] at hle
  linarith

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ']
  {D' : Matrix ι' (Fin n) ℤ} {F' : Matrix κ' (Fin n) ℝ}
  {γ' : Fin n → ℤ} {I' S' : Finset ι'} {h' : LocalData D' F' γ' I'}

theorem double_position (s : SitesMap D F D' F' (doubleStep r) I I')
    (hk : centered F k (realVec r) = -1) :
    ∃ j, ∀ y, position D' j y = centered F k (s.L y) := by
  apply s.from_zero (.inr k,true)
  intro y
  change -(F *ᵥ realVec r) k = -1 at hk
  change _ = -(F *ᵥ s.L y) k
  simp [slack_atom,Change.point,doubleStep,mulVec_add,mulVec_smul]
  linarith

theorem difference_bound (G : Global h μ) (hw : 2 < wt D I μ)
    (hc : MaxCover h I S) (hp : ContainsPair h S)
    (hf : Free D I (centered F k - centered F l))
    (hl : ∀ i ∈ S, Lower D I (centered F k - centered F l) i 1) :
    S.card ≤ largeBound := by
  obtain ⟨a,ha,ha'⟩ := proper G hw hc.2.1 hp
  obtain ⟨i,hi,j,hj,_,hu⟩ := hp
  obtain ⟨r,hr,he,hk,hl'⟩ := match_ray h
    (unlinked_single h (no_two h G.excludes) (hc.1 hi) (hc.1 hj) hu) hf (hl _ hi) (hl _ hj)
  by_cases ht : ∃ m, centered F m (realVec r) = 1
  · obtain ⟨m,hm⟩ := ht
    obtain ⟨_,t,ht,ht'⟩ := omitted_negative h G.excludes hr he hk hl' hm hc.1 hi hj hu hf hl
      ha (hc.2.2 _ ha ha')
    obtain ⟨x,y,H⟩ := match_crossing h (no_two h G.excludes) (hc.1 hi) ha hf rfl (hl _ hi)
      ⟨t,ht,rfl⟩ (by rw [ht'];norm_num) hr he hk hl'
    exact (hw.not_ge (crossing_bound G (hc.1 hi) ha (by rintro rfl;contradiction) H
      (.inr ⟨m,hm⟩))).elim
  obtain ⟨hv,hz⟩ := double_vertex h hr hk ht he
  obtain ⟨ι',κ',_,_,D',F',γ',I',s,h',_,hg⟩ := shift_data h G.excludes hv hz
  obtain ⟨μ',_,G',_⟩ := hg _ G
  obtain ⟨S',hS',he'⟩ := corresponding s hc.1
  obtain ⟨p,hp⟩ := double_position s hk
  obtain ⟨q,hq⟩ := double_position s hl'
  have ht (y) : (position D' p - position D' q) y = (centered F k - centered F l) (s.L y) := by
    rw [LinearMap.sub_apply,hp,hq,LinearMap.sub_apply]
  have hz' : (centered F k - centered F l) (doubleStep r) = 0 := by simp [doubleStep,hk,hl']
  rw [he']
  apply position_bound (a := p) G' hS'.2.1
  intro b hb y hy
  obtain ⟨a,ha⟩ := s.e.surjective (⟨b,hS'.2.1 hb⟩ : I')
  have he : (s.e a).val = b := congrArg Subtype.val ha
  rw [← he] at hb hy
  have hmin := (s.lower hz' ht a 1).mp (hl _ ((hS'.2.2 a).mp hb)) y hy
  rw [LinearMap.sub_apply] at hmin
  exact hmin.trans (sub_le_self _ (show 0 ≤ position D' q y from hy.1 q))

end GroupOptimization.TrimodularIP.Linkage
