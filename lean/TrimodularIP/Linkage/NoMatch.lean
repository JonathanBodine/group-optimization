import TrimodularIP.Linkage.Join

/-! # A matched difference cannot equal one on an entire marked triple -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k l m : κ} {v e w : Fin n → ℝ} {Q : Form n}


open GroupOptimization.TrimodularIP.Obstruction
variable {s : ℕ} {B : Matrix (Fin n) (Fin s) ℤ} {A : Matrix (Fin s) (Fin n) ℤ}
  {σ : ι → ι} {t : Fin s → ℝ}
  {C : Contract D F r B A σ}


theorem pivot_exclusion (h : LocalData D F γ I) (hn : NoTwo D I)
    (hs : S ⊆ I) (hm : Projection.Marked D I S)
    (hu : ∀ i ∈ S, Universal D I (centered F k) i)
    (hp : ∀ i ∈ S, ∀ x ∈ Lifts D I i, 1 ≤ P x)
    (hb : ∀ x i, Pivot D x i → |P x| ≤ 1) : False := by
  obtain ⟨hcard,r,hr,he⟩ := hm
  obtain ⟨c,hg,hf,hx,hl⟩ := expose h hr (by rw [he,hcard];decide)
  have hfr : Free D I c := fun _ hz ↦ hf _ hz.1
  obtain ⟨u,hsel⟩ := selectLifts (p := (Subtype.val : S → ι)) h
    (fun t ↦ hs t.property) Subtype.val_injective hfr
  have h₃ : Fintype.card S = 3 := by simp [hcard]
  have hunder : Under D I (Subtype.val : S → ι) c := by
    refine ⟨realVec r,by rw [site_image];exact (ray_fiber h hr hs).mpr he,fun v hv ↦ ?_⟩
    have hge := sum_le_sum (s := univ) fun t _ ↦ hl _ _ (hv t)
    rw [sum_const,card_univ,h₃] at hge
    rw [map_sum]
    norm_num only [nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hge
    linarith
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb',hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset ι).card < S.card by simp [hcard])
  have hne : (⟨b,hb'⟩ : S) ≠ ⟨a,ha⟩ := fun he ↦ hba (mem_singleton.mpr (congrArg Subtype.val he))
  have hit (t : S) := universal_apply (hu _ t.property) (hsel.1.lifts t)
  obtain ⟨d,hd⟩ := (hsel.tests h hn hg h₃).witness h (by simp [hcard])
    (hunder.improves h hsel.1)
    (.inr (.inl ⟨k,_,mem_univ _,_,mem_univ _,hne,hit _,hit _⟩))
  have ha' := mem_univ (⟨a,ha⟩ : S)
  obtain ⟨i,_,hi⟩ := hd.hits _ ha'
  have hh := abs_le.mp (hb _ _ (hd.edge.pivot hi))
  have hq := abs_le.mp (hb _ _ (hd.edge.exchange hd.hits ha'))
  rw [map_sub,map_sum] at hq
  have hge := sum_le_sum (s := univ) fun t _ ↦ hp _ t.property _ (hsel.1.lifts t)
  rw [sum_const,card_univ,h₃] at hge
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hge
  linarith

theorem match_exclusion (h : LocalData D F γ I) (hn : NoTwo D I)
    (hr : PositionRay D r) (he : realVec r ∈ kernel D I)
    (hk : centered F k (realVec r) = -1) (hl : centered F l (realVec r) = -1)
    (hs : S ⊆ I) (hp : ∀ i ∈ S, Lower D I (centered F k - centered F l) i 1) :
    ¬ Projection.Marked D I S := by
  intro hm
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [hm.1];decide)
  have he' := mem_kernel.mp he _ (hs hi)
  rw [← realVec_mulVec,realVec_apply,Int.cast_eq_zero] at he'
  obtain ⟨s,B,A,σ,C⟩ := choose_contract h.rows hr he'
  have h' := C.data h he ⟨i,hs hi⟩
  have hn' : NoTwo (D.submatrix σ id * B) I := by
    intro t ht hc
    obtain ⟨q,hq,hq'⟩ := C.trace h hr he ht (card_pos.mp (by omega))
    exact hn _ hq (by rw [hq',hc])
  have hu (j) (hj : j ∈ S) := diff_universal h (hp j hj)
  apply pivot_exclusion h' hn' hs (C.marked h hr he hk hn hu hm)
    (fun j hj ↦ C.universal h hr he hk (hs hj) (hu j hj))
    (P := centered (F * realMat B) k - centered (F * realMat B) l)
    _ (fun _ _ ht ↦ contraction_difference h hr C ht hk hl)
  intro j hj x hx
  obtain ⟨y,hy,rfl⟩ := C.lift_back h hr he hx
  obtain ⟨t,ht⟩ := C.residual_real h.rows hr y
  obtain ⟨q,hq,rfl⟩ := hy
  simp only [LinearMap.sub_apply,projected_center,ht,map_add,map_smul,hk,hl]
  rw [add_sub_add_right_eq_sub]
  exact hp _ hj _ (lift_mem h hq)

end GroupOptimization.TrimodularIP.Linkage
