import TrimodularIP.Linkage.StrictRay

/-! # Strict gap on a marked triple -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {p : τ → ι} {u : τ → Fin n → ℝ} {B : Set ι} {w : B → Fin n → ℝ}
  {s t : τ} {K : Finset τ}


theorem PairCost.integral (hc : PairCost F x y P) (h : LocalData D F γ I)
    (hd : realVec r ∈ kernel D I) : ∃ z : ℤ, P (realVec r) = (z:ℝ) := by
  have hh (k : κ) : ∃ z : ℤ, centered F k (realVec r) = (z:ℝ) := by
    obtain ⟨z,hz⟩ := loose_integral h r hd k
    refine ⟨-z,?_⟩
    change -(F *ᵥ realVec r) k = _
    rw [hz,Int.cast_neg]
  cases hc with
  | single k _ _ => exact hh k
  | diff k l _ _ =>
    obtain ⟨z,hz⟩ := hh k
    obtain ⟨w,hw⟩ := hh l
    exact ⟨z-w,by simp [hz,hw]⟩
  | sum k l m _ _ =>
    obtain ⟨z,hz⟩ := hh k
    obtain ⟨w,hw⟩ := hh l
    obtain ⟨v,hv⟩ := hh m
    exact ⟨z+w+v,by simp [triple,hz,hw,hv]⟩

variable [Fintype τ]

theorem gap (h : LocalData D F γ I) (hn : NoTwo D I)
    (hm : Projection.Marked D I (univ.image p)) (hp : ∀ t, p t ∈ I) (hi : Injective p)
    (hne : s ≠ t) (hc : Certified D F I P (p s) (p t)) :
    ∃ r, PositionRay D r ∧ footprint D I r = univ.image p ∧
      ∀ u : τ → Fin n → ℝ, (∀ t, u t ∈ Lifts D I (p t)) → P (realVec r)+1 ≤ P (∑ t, u t) := by
  obtain ⟨u,hs⟩ := selectLifts h hp hi hc.1
  obtain ⟨r,hr,he,hlt⟩ := strictRay h hn hm.1 (markedCost h hn hm hp hi hne hc) hs
  refine ⟨r,hr,he,fun v hv ↦ le_trans ?_ (hs.cheaper h v hv)⟩
  choose q hq eq using hs.1.lifts
  have he' : realVec ((∑ t, q t) - r) = (∑ t, u t) - realVec r := by
    rw [← show (fun t ↦ realVec (q t)) = u from funext eq]
    ext j
    simp [realVec_apply,Finset.sum_apply]
  have hk : realVec ((∑ t, q t) - r) ∈ kernel D I := by
    rw [he']
    apply mem_kernel.mpr
    intro i hi
    rw [mulVec_sub,Pi.sub_apply,(hs.1.sum_mem h univ).2 i hi,reading_bit h hr hi,he,sub_self]
  obtain ⟨z,hz⟩ := (hc.2 _ (hs.1.lifts s) _ (hs.1.lifts t)).integral h hk
  rw [he',map_sub] at hz
  have hz' : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
  have : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  linarith

omit [Fintype ι] in
theorem site_image (T : Finset ι) : univ.image (Subtype.val : T → ι) = T := by
  ext i
  simp

omit [Fintype τ] in
theorem gap_three (h : LocalData D F γ I) (hn : NoTwo D I)
    (hm : Projection.Marked D I T) {k l m : κ} (hf : Free D I (triple F k l m))
    (hu : ∀ i ∈ T, UnitMin D I (triple F k l m) i 1) :
    ∃ r, PositionRay D r ∧ footprint D I r = T ∧ triple F k l m (realVec r) ≤ 2 := by
  have hs : T ⊆ I := by
    obtain ⟨_,r,_,rfl⟩ := hm
    exact filter_subset _ _
  have hcard := hm.1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset ι).card < T.card by simp [hcard])
  have hne : (⟨b,hb⟩ : T) ≠ ⟨a,ha⟩ := fun he ↦ hba (mem_singleton.mpr (congrArg Subtype.val he))
  obtain ⟨r,hr,he,hg⟩ := gap (p := Subtype.val) h hn (by rw [site_image];exact hm)
    (fun t ↦ hs t.property) Subtype.val_injective hne
    (certified_sum h hf (hu _ hb).1 (hu _ ha).1)
  choose q hq eq using fun t : T ↦ (hu _ t.property).2
  have hh := hg (fun t ↦ realVec (q t)) fun t ↦ ⟨_,hq t,rfl⟩
  rw [site_image] at he
  refine ⟨r,hr,he,?_⟩
  rw [map_sum,sum_congr rfl (fun t _ ↦ eq t),sum_const,card_univ,Fintype.card_coe,hcard] at hh
  norm_num at hh
  linarith

end GroupOptimization.TrimodularIP.Linkage
