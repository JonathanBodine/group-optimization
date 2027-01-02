import TrimodularIP.Linkage.Score

/-! # The minimum of a free centered row on a fiber -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

variable {k : κ} {a : ι → ℝ}

def Admissible (D : Matrix ι (Fin n) ℤ) (I : Finset ι) (P : Form n) (S : Finset ι) :=
  S ⊆ I ∧ (∀ i ∈ S, Universal D I P i) ∧ ∀ T ⊆ S, ¬ Marked D I T

omit [Fintype ι] in
theorem score_bit (hs : S ⊆ I) :
    score I T (bit S) = ((T ∩ S).card : ℝ) - (S.card:ℝ) / 3 := by
  have he (A : Finset ι) : ∑ i ∈ A, bit S i = ((A ∩ S).card:ℝ) := by
    simp [bit]
  rw [score,he,he,inter_eq_right.mpr hs]

theorem dominant (h : LocalData D F γ I) (hf : Free D I (centered F k))
    (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∃ y S, 0 ≤ realMat D *ᵥ y ∧ Over D I y a ∧ S ⊆ I ∧ Dominant D I (centered F k) S ∧
      centered F k y = score I S a := by
  obtain ⟨x,hx,ho⟩ := over_exists h ha
  obtain ⟨y,_,hy,hn,bn,hb,he,hz⟩ := fiberPrices hf hx
  obtain ⟨S,hs,hs'⟩ := hb.split h he
  have hov : Over D I y a := fun i hi ↦ by
    have hy' := mem_kernel.mp hy i hi
    rw [mulVec_sub,Pi.sub_apply,sub_eq_zero] at hy'
    exact hy'.trans (ho i hi)
  refine ⟨y,S,hn,hov,hs,fun v hv ↦ ?_,?_⟩
  · rw [hs' v]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ mul_nonneg (bn i) (hv i))
  rw [hs',hz,zero_add,score_over hov hs]

theorem Dominant.admissible (hd : Dominant D I (centered F k) S) (h : LocalData D F γ I)
    (hs : S ⊆ I) : Admissible D I (centered F k) S := by
  refine ⟨hs,fun i hi r hr ↦ ?_,?_⟩
  · have hh := hd _ hr.1.nonneg
    rw [score_over (a := bit {i}) (lift_mem h hr).2 hs,
      score_bit (singleton_subset_iff.mpr (hs hi)),
      inter_eq_right.mpr (singleton_subset_iff.mpr hi),card_singleton] at hh
    norm_num at hh
    exact (centered_lift h hr k).resolve_right (by intro he;linarith)
  rintro T ht ⟨hc,r,hr,hf⟩
  have hh := hd _ hr.nonneg
  have ht' := ht.trans hs
  rw [score_over (a := bit T) ((ray_fiber h hr ht').mpr hf).2 hs,score_bit ht',
    inter_eq_right.mpr ht,hc] at hh
  have hle : |centered F k (realVec r)| ≤ 1 := by
    change |-(F *ᵥ realVec r) k| ≤ _
    rw [abs_neg];exact h.rows.loose_le hr k
  norm_num at hh
  linarith [abs_le.mp hle]

variable [Fintype κ]
theorem Admissible.noMulti (ha : Admissible D I P S)
    (h : LocalData D F γ I) (hx : Excludes D F γ) : NoMulti D I S := by
  intro r hr hs
  by_contra! hge
  obtain ⟨T,ht,hm⟩ := markedTriple h hx hr hge
  exact ha.2.2 T (ht.trans hs) hm

theorem Admissible.dominant (ha : Admissible D I (centered F k) S)
    (h : LocalData D F γ I) (hx : Excludes D F γ) (hf : Free D I (centered F k)) :
    Dominant D I (centered F k) S := by
  obtain ⟨y,T,hn,ho,ht,hd,he⟩ := Linkage.dominant h hf (a := bit S)
    (fun i _ ↦ by simp [bit];split <;> norm_num)
  obtain ⟨v,hv,u,hu,rfl⟩ := (minkowski h ha.1 (ha.noMulti h hx)).mp ⟨hn,ho⟩
  have hmin (i) (hi : i ∈ S) : 2/3 ≤ centered F k (u i) :=
    ((universal_iff h (ha.1 hi) hf).mp (ha.2.1 i hi)).1 _ (hull_subset h i (hu i hi))
  have hle := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul] at hle
  rw [map_add,map_sum,score_bit ha.1] at he
  have hcard : S.card ≤ (T ∩ S).card := by
    exact_mod_cast (show (S.card:ℝ) ≤ ((T ∩ S).card:ℝ) by linarith [hf _ hv])
  have hs : S ⊆ T := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right hcard)
  intro z hz
  apply le_trans _ (hd z hz)
  exact sub_le_sub (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ hz i)) le_rfl

/-- Claim on the fiber minimum. Both extrema are attained. -/
theorem freeValue (h : LocalData D F γ I) (hx : Excludes D F γ)
    (hf : Free D I (centered F k)) (ha : ∀ i ∈ I, 0 ≤ a i) :
    ∃ y W, 0 ≤ realMat D *ᵥ y ∧ Over D I y a ∧ Admissible D I (centered F k) W ∧
      centered F k y = score I W a ∧
      (∀ z, 0 ≤ realMat D *ᵥ z → Over D I z a → centered F k y ≤ centered F k z) ∧
      ∀ T, Admissible D I (centered F k) T → score I T a ≤ score I W a := by
  obtain ⟨y,W,hn,ho,hw,hd,he⟩ := dominant h hf ha
  refine ⟨y,W,hn,ho,hd.admissible h hw,he,fun z hz ha ↦ ?_,fun T ht ↦ ?_⟩
  · rw [he,← score_over ha hw]
    exact hd z hz
  rw [← he,← score_over ho ht.1]
  exact ht.dominant h hx hf y hn

end GroupOptimization.TrimodularIP.Linkage
